module

public import Rubik.OddHTMKernelFastRosterHints
public import Rubik.OddHTMKernelSixTurnRoster
import Mathlib.Tactic

/-! Check contiguous slices of the six-turn roster. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

def checkFinSlice {n : Nat} (check : Fin n → Bool) (size block : Nat) : Bool :=
  (List.range size).all fun offset =>
    let index := size * block + offset
    if fits : index < n then check ⟨index, fits⟩ else true

theorem checkFinSlice_sound {n size blocks : Nat} {check : Fin n → Bool}
    (positive : 0 < size) (covers : n ≤ blocks * size)
    (slices : ∀ b : Fin blocks, checkFinSlice check size b.val = true) (i : Fin n) : check i = true := by
  let b : Fin blocks := ⟨i.val / size, (Nat.div_lt_iff_lt_mul positive).mpr (i.isLt.trans_le covers)⟩
  have offset : i.val % size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ positive)
  have decoded : size * b.val + i.val % size = i.val := Nat.div_add_mod _ _
  have ok := List.all_eq_true.mp (slices b) _ offset
  change (if h : size * b.val + i.val % size < n then check ⟨_, h⟩ else true) = true at ok
  simpa only [decoded, dite_eq_left i.isLt] using ok

def checkSixTurnRosterRecord (i : Fin 28367) : Bool :=
  let key := recordedWordKey (sixTurnRosterWord i)
  let witness := checkFastCanonical key && (recordedJobAddress key == sixTurnRosterRank i)
  let ordered := if h : i.val + 1 < 28367 then
    decide (sixTurnRosterRank i < sixTurnRosterRank ⟨i.val + 1, h⟩)
  else true
  witness && ordered

private theorem fin_strictMono_of_adjacent {n : Nat} (f : Fin n → Nat)
    (next : ∀ (i : Fin n) (hi : i.val + 1 < n), f i < f ⟨i.val + 1, hi⟩) : StrictMono f := by
  intro a b ab
  have lt : a.val < b.val := ab
  have aux (gap : Nat) (j : Fin n) (hj : j.val = a.val + gap + 1) : f a < f j := by
    induction gap generalizing j with
    | zero =>
      have hj' : a.val + 1 < n := by have := j.isLt; omega
      have same : (⟨a.val + 1, hj'⟩ : Fin n) = j := by
        apply Fin.ext
        change a.val + 1 = j.val
        omega
      exact same ▸ next a hj'
    | succ gap ih =>
      let prev : Fin n := ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
      have prevVal : prev.val = a.val + gap + 1 := by simp only [prev]; omega
      have nextVal : prev.val + 1 = j.val := by omega
      have fits : prev.val + 1 < n := nextVal.symm ▸ j.isLt
      have same : (⟨prev.val + 1, fits⟩ : Fin n) = j := Fin.ext nextVal
      exact (ih prev prevVal).trans (same ▸ next prev fits)
  exact aux (b.val - a.val - 1) b (by omega)

theorem checkSixTurnRosterRecords_sound (checked : ∀ i, checkSixTurnRosterRecord i = true) :
    SixTurnWitnessesChecked ∧ StrictMono sixTurnRosterRank := by
  constructor
  · intro i
    simpa only [checkSixTurnRosterWord, checkRosterWordAddress, checkFastCanonical_eq] using
      (Bool.and_eq_true_iff.mp (checked i)).1
  · apply fin_strictMono_of_adjacent
    intro i hi
    have ordered := (Bool.and_eq_true_iff.mp (checked i)).2
    exact of_decide_eq_true (by simpa only [dite_eq_left hi] using ordered)

def checkSixTurnExtensionAt (base : Fin 6022) (codes : Nat) (turn : Fin 18) : Bool :=
  checkFastKeyHint sixTurnRosterRank (recordedNextWordKey (recordedPhase (fiveTurnAxialWord base)) turn)
    ((codes >>> (19 * turn.val)) &&& (2 ^ 19 - 1))

theorem checkSixTurnExtensionAt_sound (base : Fin 6022) (codes : Nat) (turn : Fin 18)
    (checked : checkSixTurnExtensionAt base codes turn = true) :
    ∃ code, checkIndexedRosterHint sixTurnRosterRank (fiveTurnAxialWord base ++ [turn]) code = true := by
  exact ⟨_, by simpa only [checkSixTurnExtensionAt, recordedNextWordKey_eq, checkFastKeyHint_eq] using checked⟩

end Rubik.Cube.Odd.HTM.KernelCover
