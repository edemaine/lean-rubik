module
public import Rubik.PackedDigitsFin
public import Rubik.PackedPartitions
import all Rubik.PackedFieldPerm
import all Rubik.PackedPartitions
import Mathlib.Tactic

/-! Verify histogram batches by treating a packed table as a single integer
with separate radix digits for the tail masks. -/

@[expose] public section

namespace Rubik.PackedDigits
open Rubik.Network Finset

/-- Reuse a bank of wire bitmaps while applying a packed transposition. -/
def swapCached {n : Nat} (wire : Fin n → Nat) (a b : Fin n) (data : Nat) : Nat :=
  let low := min a b
  let high := max a b
  let span := 2 ^ high.val - 2 ^ low.val
  let x := wire low
  let y := wire high
  forceNat (x ^^^ y) fun differs =>
    (data ^^^ (data &&& differs)) |||
      (((data &&& x &&& differs) <<< span) ||| ((data &&& y &&& differs) >>> span))

theorem swapCached_eq {n : Nat} (wire : Fin n → Nat)
    (checked : ∀ i, wire i = wireBitmap n i.val) (a b : Fin n) (data : Nat) :
    swapCached wire a b data = swapInputBitmap a b data := by
  rcases lt_trichotomy a b with ab | rfl | ba
  · have order : a.val ≤ b.val := ab.le
    simp [swapCached, forceNat_eq, checked, swapInputBitmap, swapBitmapOrdered,
      onlyWire, ab, Nat.land_assoc, min_eq_left order, max_eq_right order]
    rw [Nat.xor_comm (wireBitmap n ↑b)]
  · simp [swapCached, forceNat_eq, swapInputBitmap]
  · have order : b.val ≤ a.val := ba.le
    simp [swapCached, forceNat_eq, checked, swapInputBitmap, swapBitmapOrdered,
      onlyWire, not_lt_of_ge ba.le, ba, Nat.land_assoc, min_eq_right order, max_eq_left order]
    rw [Nat.xor_comm (wireBitmap n ↑a)]

def preimageStepsCached {n : Nat} (wire : Fin n → Nat) :
    List (Fin n × Fin n) → Nat → Nat
  | [], data => data
  | (a,b)::tail, data => forceNat (preimageStepsCached wire tail data) (swapCached wire a b)

theorem preimageStepsCached_eq {n : Nat} (wire : Fin n → Nat)
    (checked : ∀ i, wire i = wireBitmap n i.val) (swaps : List (Fin n × Fin n)) (bits : Nat) :
    preimageStepsCached wire swaps bits = preimageSteps swaps bits := by
  induction swaps with
  | nil => rfl
  | cons move rest ih =>
    obtain ⟨a,b⟩ := move
    rw [preimageStepsCached, preimageSteps, forceNat_eq, forceNat_eq, ih, swapCached_eq _ checked]

/-- A submask of an encoded zero-or-one table has the same digit layout. -/
theorem encodeFin_of_support_subset {n width : Nat} (positive : 0 < width)
    (target : Fin n → Bool) (mask : Nat)
    (inside : ∀ bit, mask.testBit bit = true →
      (encodeFin width (fun i => (target i).toNat)).testBit bit = true) :
    mask = encodeFin width (fun i : Fin n => (mask.testBit (width * i.val)).toNat) := by
  have bitBound (b : Bool) : b.toNat < 2 ^ width := by
    cases b
    · exact Nat.two_pow_pos _
    · exact Nat.one_lt_two_pow (Nat.ne_of_gt positive)
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have jLt : j < width := Nat.mod_lt _ positive
  have split : width * i + j = k := by
    simpa only [i, j, Nat.add_comm] using Nat.mod_add_div k width
  rw [← split, encodeFin_testBit _ _ (fun _ => bitBound _) _ _ jLt]
  by_cases iLt : i < n
  · rw [dite_eq_left iLt]
    by_cases j0 : j = 0
    · cases h : mask.testBit (width * i) <;> simp [j0, h]
    · have one : (1 : Nat).testBit j = false := by
        rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm j0]
      have absent : mask.testBit (width * i + j) = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        have h := inside _ present
        rw [encodeFin_testBit _ _ (fun _ => bitBound _) _ _ jLt, dite_eq_left iLt] at h
        cases bit : target ⟨i, iLt⟩ <;> simp [bit, one] at h
      cases h : mask.testBit (width * i) <;> simp [one, absent]
  · rw [dite_eq_right iLt]
    apply Bool.eq_false_iff.mpr
    intro present
    have h := inside _ present
    rw [encodeFin_testBit _ _ (fun _ => bitBound _) _ _ jLt, dite_eq_right iLt] at h
    contradiction

/-- Checking the partition in packed form certifies that every cell mask is
the encoding of a subset on the original lane domain. -/
theorem cellMask_eq_encodeFin {n width : Nat} (positive : 0 < width)
    (target : Fin n → Bool) (cells : List Nat) (idx : Fin cells.length)
    (checked : checkPackedPartition (encodeFin width (fun i => (target i).toNat)) cells 0 = true) :
    cells[idx.val] =
      encodeFin width (fun i : Fin n => (cells[idx.val].testBit (width * i.val)).toNat) := by
  apply encodeFin_of_support_subset positive target
  intro bit present
  let lane : Fin (bit + 1) := ⟨bit, Nat.lt_succ_self _⟩
  have h : lane ∈ (univ : Finset (Fin cells.length)).biUnion
      (fun idx => Network.lanesOf (n := bit + 1) cells[idx.val]) := by
    exact mem_biUnion.mpr ⟨idx, mem_univ _, mem_filter.mpr ⟨mem_univ _, present⟩⟩
  rw [(checkPackedPartition_sound _ _ checked).1] at h
  exact (mem_filter.mp h).2

/-- Applying the checked wire bank to a field permutation is equivalent
to tracing the switches on the original lane indices. -/
def preimageFieldsCached {n : Nat} (bits : Nat) (wire : Fin (bits + n) → Nat)
    (swaps : List (Fin n × Fin n)) (data : Nat) : Nat :=
  preimageStepsCached wire (liftFieldSwaps bits swaps) data

theorem preimageFieldsCached_eq {n : Nat} (bits : Nat) (wire : Fin (bits + n) → Nat)
    (checked : ∀ i, wire i = wireBitmap (bits + n) i.val)
    (swaps : List (Fin n × Fin n)) (data : Nat) :
    preimageFieldsCached bits wire swaps data = preimageFields bits swaps data :=
  preimageStepsCached_eq wire checked _ _

/-- Encode the coefficient assigned by the unique cell covering each active
lane. A bound on the coefficients also bounds the entire input row. -/
theorem cellWeights_encodeFin {n width : Nat} (positive : 0 < width)
    (target : Fin n → Bool) (cells : List Nat) (coeff : Fin cells.length → Nat) (cap : Nat)
    (coeffBound : ∀ i, coeff i ≤ cap)
    (checked : checkPackedPartition (encodeFin width (fun i => (target i).toNat)) cells 0 = true) :
    let weights (j : Fin n) :=
      ∑ i : Fin cells.length, coeff i * (cells[i.val].testBit (width * j.val)).toNat
    (∑ i : Fin cells.length, coeff i * cells[i.val]) = encodeFin width weights ∧
      ∀ j, weights j ≤ cap := by
  classical
  dsimp only
  constructor
  · rw [encodeFin_sum]
    apply sum_congr rfl
    intro i _
    rw [encodeFin_mul, ← cellMask_eq_encodeFin positive target cells i checked]
  · intro j
    let bit := width * j.val
    have total := checkPackedPartition_count _ _ _ bit checked
    simp only [Nat.zero_testBit, Bool.toNat_false, zero_add] at total
    have mapped : List.ofFn (fun i : Fin cells.length => (cells[i.val].testBit bit).toNat) =
        cells.map (fun m => (m.testBit bit).toNat) := by
      calc
        _ = (List.ofFn (fun i : Fin cells.length => cells[i.val])).map
            (fun m => (m.testBit bit).toNat) := by rw [List.map_ofFn]; rfl
        _ = _ := by rw [List.ofFn_getElem]
    rw [← mapped, List.sum_ofFn] at total
    calc
      _ ≤ ∑ i : Fin cells.length, cap * (cells[i.val].testBit bit).toNat :=
        sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (coeffBound i))
      _ = cap * ((encodeFin width (fun i => (target i).toNat)).testBit bit).toNat := by
        rw [← mul_sum, total]
      _ ≤ cap := by
        cases (encodeFin width (fun i => (target i).toNat)).testBit bit <;> simp

/-- A whole histogram batch is certified by one equality of natural
numbers. The bound on each aggregate digit rules out carries. -/
theorem digit_routed_histogram {R : Type*} {n : Nat} (bits : Nat)
    (routes : Finset R) (swaps : R → List (Fin n × Fin n))
    (source : R → Fin (2 ^ n) → Nat) (histogram : Nat)
    (cap : R → Nat) (sourceBound : ∀ r ∈ routes, ∀ i, source r i ≤ cap r)
    (totalBound : (∑ r ∈ routes, cap r) < 2 ^ (2 ^ bits))
    (checked : (∑ r ∈ routes,
      permuteFields bits (swaps r) (encodeFin (2 ^ bits) (source r))) = histogram)
    (i : Fin (2 ^ n)) :
    digit (2 ^ bits) i.val histogram =
      ∑ r ∈ routes, source r (Rubik.eval bitSwap (swaps r) (BitVec.ofFin i)).toFin := by
  rw [← checked]
  have encoded : (∑ r ∈ routes, permuteFields bits (swaps r) (encodeFin (2 ^ bits) (source r))) =
    encodeFin (2 ^ bits) (fun i => ∑ r ∈ routes,
      source r (Rubik.eval bitSwap (swaps r) (BitVec.ofFin i)).toFin) := by
    rw [encodeFin_sum]
    apply sum_congr rfl
    intro r hr
    apply permuteFields_encodeFin
    intro j
    exact (sourceBound r hr j).trans_lt
      ((single_le_sum (fun _ _ => Nat.zero_le _) hr).trans_lt totalBound)
  rw [encoded]
  apply digit_encodeFin
  intro lane
  exact (sum_le_sum fun r hr => sourceBound r hr _).trans_lt totalBound


end Rubik.PackedDigits
