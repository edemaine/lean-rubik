module

public import Rubik.Slotnet61LookaheadPlanes
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Count the set bits of a packet by collecting positions modulo 24.
An entire residue class is counted by one reduction modulo 2^24 - 1. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Network

def strideMask (lanes : Nat) : Nat := (2 ^ (24 * lanes) - 1) / (2 ^ 24 - 1)

theorem strideMask_succ (lanes : Nat) :
    strideMask (lanes + 1) = appendBitmap 24 1 (strideMask lanes) := by
  have step (a : Nat) : (∑ j ∈ range (lanes + 1), a ^ j) =
      a * (∑ j ∈ range lanes, a ^ j) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
  unfold strideMask
  rw [pow_mul, pow_mul, ← Nat.geomSum_eq (by decide : 2 ≤ 2 ^ 24) (lanes + 1),
    ← Nat.geomSum_eq (by decide : 2 ≤ 2 ^ 24) lanes, step]
  unfold appendBitmap
  rw [show 1 % (1 <<< 24) = 1 by decide, Nat.lor_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 24)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem strideMask_land (lanes x : Nat) :
    x &&& strideMask (lanes + 1) =
      (x.testBit 0).toNat + ((x >>> 24) &&& strideMask lanes) * 2 ^ 24 := by
  let y := (x >>> 24) &&& strideMask lanes
  have hsmall : (x.testBit 0).toNat < 2 ^ 24 := by cases x.testBit 0 <;> decide
  have hrepr : (x.testBit 0).toNat + y * 2 ^ 24 = appendBitmap 24 (x.testBit 0).toNat y := by
    unfold appendBitmap
    rw [show (1 : Nat) <<< 24 = 2 ^ 24 by decide, Nat.mod_eq_of_lt hsmall,
      Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hsmall,
      Nat.shiftLeft_eq, Nat.add_comm]
  rw [hrepr, strideMask_succ]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 24
  · rw [appendBitmap_testBit_low _ _ _ _ hi, appendBitmap_testBit_low _ _ _ _ hi]
    by_cases hz : i = 0
    · subst i
      cases x.testBit 0 <;> decide
    · have h1 : (1 : Nat).testBit i = false := by
        exact Nat.testBit_lt_two_pow (by
          exact (show 1 < (2 : Nat)^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, Bool.and_false]
      cases x.testBit 0 <;> simp [h1]
  · have hh : 24 ≤ i := Nat.le_of_not_gt hi
    rw [appendBitmap_testBit_high _ _ _ _ hh, appendBitmap_testBit_high _ _ _ _ hh]
    simp [y, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_of_le hh]

def residueCount (lanes x : Nat) : Nat :=
  (x &&& strideMask lanes) % (2 ^ 24 - 1)

theorem residueCount_eq (lanes x : Nat) (hl : lanes < 2 ^ 24 - 1) :
    residueCount lanes x = ∑ j ∈ range lanes, (x.testBit (24 * j)).toNat := by
  have hsum (k x : Nat) : (∑ j ∈ range k, (x.testBit (24 * j)).toNat) ≤ k := by
    calc
      _ ≤ ∑ _ ∈ range k, (1 : Nat) := Finset.sum_le_sum fun i _ => by cases x.testBit (24*i) <;> decide
      _ = _ := by simp
  induction lanes generalizing x with
  | zero => simp [residueCount, strideMask]
  | succ n ih =>
    have hn : n < 2 ^ 24 - 1 := by omega
    unfold residueCount
    rw [strideMask_land, Nat.add_mod, Nat.mul_mod,
      show (2 ^ 24 : Nat) % (2 ^ 24 - 1) = 1 by decide, Nat.mul_one]
    rw [show ((x >>> 24) &&& strideMask n) % (2 ^ 24 - 1) =
      residueCount n (x >>> 24) from rfl, ih _ hn]
    rw [Nat.mod_eq_of_lt ((hsum n (x >>> 24)).trans_lt hn)]
    rw [Nat.mod_eq_of_lt (show (x.testBit 0).toNat < 2 ^ 24 - 1 by cases x.testBit 0 <;> decide)]
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_shiftRight, Nat.mul_succ, mul_zero]
    have he : ∀ j : Nat, 24 + 24 * j = 24 * j + 24 := fun j => Nat.add_comm _ _
    simp only [he]
    rw [Nat.mod_eq_of_lt]
    · ac_rfl
    · have h := hsum (n + 1) x
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.mul_succ, mul_zero] at h
      simpa only [Nat.add_comm, Nat.mul_comm] using lt_of_le_of_lt h hl

def fastCount (lanes x : Nat) : Nat :=
  ((List.range 24).map fun i => residueCount lanes (x >>> i)).sum

theorem fastCount_eq_sum (lanes x : Nat) (hl : lanes < 2 ^ 24 - 1) :
    fastCount lanes x = ∑ i ∈ range (lanes * 24), (x.testBit i).toNat := by
  simp only [fastCount, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    residueCount_eq _ _ hl, Nat.testBit_shiftRight]
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  rw [← (finProdFinEquiv (m := lanes) (n := 24)).sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv_apply_val]

def packetBranchCount (size data : Nat) (complement : Bool) : Nat :=
  let used := 2 ^ size - 1
  fastCount ((size + 23) / 24) ((data ^^^ (if complement then used else 0)) &&& used)

theorem packetBranchCount_eq {size : Nat} (hsize : (size + 23) / 24 < 2 ^ 24 - 1) (data : Nat)
    (complement : Bool) :
    packetBranchCount size data complement =
      (Finset.univ.filter fun i : Fin size => data.testBit i.val ^^ complement).card := by
  let used := 2 ^ size - 1
  have hbit (i : ℕ) :
      ((data ^^^ (if complement then used else 0)) &&& used).testBit i =
        (decide (i < size) && (data.testBit i ^^ complement)) := by
    rw [Nat.testBit_and, Nat.testBit_xor]
    simp only [used, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < size
    · cases complement <;> simp [hi]
    · simp [hi]
  rw [packetBranchCount, fastCount_eq_sum _ _ hsize]
  have hpad : size ≤ (size + 23) / 24 * 24 := by omega
  rw [← Nat.add_sub_of_le hpad, Finset.sum_range_add]
  have hzero : (∑ i ∈ range ((size + 23) / 24 * 24 - size),
        (((data ^^^ (if complement then used else 0)) &&& used).testBit (size + i)).toNat) = 0 := by
    simp [hbit, show ∀ i : Nat, ¬ size + i < size by omega]
  rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range]
  simp only [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  change (((data ^^^ (if complement then used else 0)) &&& used).testBit i.val).toNat = _
  rw [hbit, decide_eq_true i.isLt, Bool.true_and]
  cases data.testBit i.val ^^ complement <;> rfl

end Rubik.Cube.Slotnet61.Lookahead
