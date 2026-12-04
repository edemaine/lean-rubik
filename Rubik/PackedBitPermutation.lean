module

public import Rubik.PackedFieldPerm
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! A checked list of disjoint swaps acts as one permutation on every column
of a packed table. The proof of bijectivity is independent of the table. -/

@[expose] public section

namespace Rubik.Network

theorem BitRouteStage.pull_involutive (s : BitRouteStage) (hs : s.valid = true) :
    Function.Involutive s.pull := by
  have disjoint (i : Nat) :
      (s.lower.testBit i && (s.lower <<< s.distance).testBit i) = false := by
    have hz : s.lower &&& (s.lower <<< s.distance) = 0 := beq_iff_eq.mp hs
    simpa only [Nat.testBit_and, Nat.zero_testBit] using
      congrArg (fun x : Nat => x.testBit i) hz
  intro i
  by_cases low : s.lower.testBit i = true
  · have here : s.pull i = i + s.distance := by simp [BitRouteStage.pull, low]
    have le : s.distance ≤ i + s.distance := by omega
    have back : i + s.distance - s.distance = i := by omega
    have upper : (s.lower <<< s.distance).testBit (i + s.distance) = true := by
      simp [Nat.testBit_shiftLeft, le, back, low]
    have next : s.lower.testBit (i + s.distance) = false := by
      simpa only [upper, Bool.and_true] using disjoint (i + s.distance)
    rw [here]
    simp [BitRouteStage.pull, next, le, back, low]
  · have notLow := Bool.eq_false_iff.mpr low
    by_cases high : (s.lower <<< s.distance).testBit i = true
    · obtain ⟨le, lower⟩ : s.distance ≤ i ∧ s.lower.testBit (i - s.distance) = true := by
        simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using high
      have here : s.pull i = i - s.distance := by simp [BitRouteStage.pull, notLow, le, lower]
      rw [here]
      simp [BitRouteStage.pull, lower, Nat.sub_add_cancel le]
    · have off : (decide (s.distance ≤ i) && s.lower.testBit (i - s.distance)) = false := by
        simpa only [Nat.testBit_shiftLeft] using Bool.eq_false_iff.mpr high
      have here : s.pull i = i := by simp [BitRouteStage.pull, notLow, off]
      rw [here, here]

private theorem pull_bounded (s : BitRouteStage) {width j : Nat} (hj : j < width)
    (h : (s.lower <<< s.distance) < 2 ^ width) : s.pull j < width := by
  unfold BitRouteStage.pull
  split
  · rename_i bit
    by_contra! out
    have ht := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) out))
    simp [Nat.testBit_shiftLeft, show s.distance ≤ j + s.distance by omega, bit] at ht
  · split <;> omega

theorem routeIndex_bounded (width : Nat) (stages : List BitRouteStage)
    (bounded : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ width)
    (j : Fin width) : routeIndex stages j.val < width := by
  induction stages with
  | nil => exact j.isLt
  | cons s ss ih =>
    change s.pull (routeIndex ss j.val) < width
    exact pull_bounded s (ih fun t ht => bounded t (List.mem_cons_of_mem _ ht))
      (bounded s List.mem_cons_self)

/-- Check a bitmap bound without evaluating a power with a bitmap-sized exponent. -/
theorem lt_pow_of_shiftRight_zero (value width : Nat) (h : value >>> width = 0) :
    value < 2 ^ width := by
  rw [Nat.shiftRight_eq_div_pow] at h
  by_contra! larger
  exact (Nat.ne_of_gt (Nat.div_pos larger (Nat.two_pow_pos _))) h

/-- The destination-to-source map shared by all columns. -/
noncomputable def bitRouteEquiv (width : Nat) (stages : List BitRouteStage)
    (disjoint : ∀ s ∈ stages, s.valid = true)
    (bounded : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ width) :
    Equiv.Perm (Fin width) :=
  Equiv.ofBijective
    (fun j => ⟨routeIndex stages j.val, routeIndex_bounded width stages bounded j⟩)
    (Finite.injective_iff_bijective.mp (by
      have inj : Function.Injective (routeIndex stages) := by
        induction stages with
        | nil => exact fun _ _ h => h
        | cons s ss ih =>
          apply (s.pull_involutive (disjoint _ List.mem_cons_self)).injective.comp
          exact ih (fun t ht => disjoint t (List.mem_cons_of_mem _ ht))
            (fun t ht => bounded t (List.mem_cons_of_mem _ ht))
      intro i j h
      exact Fin.ext (inj (congrArg Fin.val h))))

theorem bitRouteEquiv_apply (width : Nat) (stages : List BitRouteStage) (disjoint bounded)
    (j : Fin width) :
    (bitRouteEquiv width stages disjoint bounded j).val = routeIndex stages j.val := by
  simp only [bitRouteEquiv, Equiv.coe_ofBijective]

/-- Evaluate one swap layer using a shared bitmap of changed lower endpoints. -/
def applyBitRouteStage (s : BitRouteStage) (bits : Nat) : Nat :=
  PackedDigits.forceNat (((bits >>> s.distance) ^^^ bits) &&& s.lower) fun diff =>
    bits ^^^ diff ^^^ (diff <<< s.distance)

/-- Apply a route to a column, evaluating each layer before the next. -/
def applyBitRoute (stages : List BitRouteStage) (bits : Nat) : Nat :=
  stages.foldl (fun data s => PackedDigits.forceNat (applyBitRouteStage s data) id) bits

private theorem applyBitRouteStage_eq {width : Nat} (positive : 0 < width)
    (s : BitRouteStage) (bounded : (s.lower <<< s.distance) < 2 ^ width) (bits : Nat) :
    applyBitRouteStage s bits = applyRowsStage width 1 s bits := by
  have spread (m : Nat) (hm : m < 2 ^ width) : spreadRows width 1 m = m := by
    have h : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    simp only [spreadRows, pow_one, Nat.mod_eq_of_lt hm, Nat.div_self h, Nat.mul_one]
  rw [applyBitRouteStage, PackedDigits.forceNat_eq, applyRowsStage,
    spread _ (Nat.le_shiftLeft.trans_lt bounded), spread _ bounded]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : s.distance ≤ i
  · simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and,
      decide_eq_true h, Bool.true_and, Nat.add_sub_of_le h]
    rw [Bool.xor_comm (bits.testBit i) (bits.testBit (i - s.distance)),
      Bool.xor_comm (bits.testBit (s.distance + i)) (bits.testBit i)]
  · simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and,
      decide_eq_false h, Bool.false_and, Bool.and_false, Bool.xor_comm]

theorem applyBitRoute_testBit (width : Nat) (stages : List BitRouteStage)
    (disjoint : ∀ s ∈ stages, s.valid = true)
    (bounded : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ width) (bits : Nat) (j : Fin width) :
    (applyBitRoute stages bits).testBit j.val =
      bits.testBit (bitRouteEquiv width stages disjoint bounded j).val := by
  have positive : 0 < width := Nat.zero_lt_of_lt j.isLt
  have eq (bits : Nat) : applyBitRoute stages bits = applyRowsRoute width 1 stages bits := by
    induction stages generalizing bits with
    | nil => rfl
    | cons s ss ih =>
      change applyBitRoute ss (PackedDigits.forceNat (applyBitRouteStage s bits) id) =
        applyRowsRoute width 1 ss (applyRowsStage width 1 s bits)
      rw [PackedDigits.forceNat_eq, id_eq, applyBitRouteStage_eq positive s (bounded s List.mem_cons_self)]
      exact ih (fun t ht => disjoint t (List.mem_cons_of_mem _ ht))
        (fun t ht => bounded t (List.mem_cons_of_mem _ ht)) _
  rw [eq, bitRouteEquiv_apply]
  simpa only [Nat.mul_zero, Nat.zero_add] using
    applyRowsRoute_testBit width 1 stages disjoint bounded bits 0 j.val (by decide) j.isLt

end Rubik.Network
