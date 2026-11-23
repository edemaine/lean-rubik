module

public import Rubik.Physical61Data
public meta import Rubik.Physical61Data
public meta import Rubik.Network
import Mathlib.Tactic

/-! Universality of the 61 physical templates on the full 24-wire orbit. -/

@[expose] public section

namespace Rubik.Cube

open Network

/-- All wire permutations after the first group of eight has been separated. -/
def physical61TailSwaps : List (List (Fin 16 × Fin 16)) :=
  middleSplit ++ middlePairSplit.map (liftSwaps (Fin.castAdd 8)) ++
    finalPairSplit.map (liftSwaps (Fin.natAdd 8))

def physical61Swaps : List (List (Fin 24 × Fin 24)) :=
  split24to8 ++ split8to4.map (liftSwaps (Fin.castAdd 16)) ++
    physical61TailSwaps.map (liftSwaps (Fin.natAdd 8))

theorem physical61Swaps_eq : physical61Templates.map StageTemplate.swaps = physical61Swaps := by
  decide

private theorem middleSplit_correct (x : BitVec 16) (hx : x.cpop.toNat = 8) :
    CanSolve (bitNetwork middleSplit) (255 : BitVec 16) x := by
  apply checkBinary_correct _ _ _ ?_ x hx
  decide +native

private theorem middlePairSplit_correct (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    CanSolve (bitNetwork middlePairSplit) (15 : BitVec 8) x := by
  apply checkBinary_correct _ _ _ ?_ x hx
  decide +native

private theorem finalPairSplit_correct (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    CanSolve (bitNetwork finalPairSplit) (15 : BitVec 8) x := by
  apply checkBinary_correct _ _ _ ?_ x hx
  decide +native

private theorem colorNetwork_append {n : ℕ} {C : Type*}
    (a b : List (List (Fin n × Fin n))) :
    colorNetwork (C := C) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append

private theorem physical61Tail_sorts (q : Fin 16 → Color) (hq : Reorders tailTarget q) :
    CanSolve (colorNetwork physical61TailSwaps) tailTarget q := by
  let flag := fun c : Color => decide (c = 2 ∨ c = 3)
  have hl : ∀ i : Fin 8, flag (pairTarget 2 3 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 8, flag (pairTarget 4 5 i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 16,
      x.cpop.toNat = (pack (flag ∘ tailTarget)).cpop.toNat →
      CanSolve (bitNetwork middleSplit) (pack (flag ∘ tailTarget)) x := by
    have hmask : pack (flag ∘ tailTarget) = (255 : BitVec 16) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact middleSplit_correct
  rw [physical61TailSwaps, colorNetwork_append, colorNetwork_append,
    colorNetwork_onLeft, colorNetwork_onRight]
  exact sort_of_split _ _ flag hl hr middleSplit (colorNetwork middlePairSplit)
    (colorNetwork finalPairSplit) hc (pairNetwork_correct _ middlePairSplit_correct 2 3 (by decide))
    (pairNetwork_correct _ finalPairSplit_correct 4 5 (by decide)) q hq

/-- The actual reorientations of the appendix words still give a universal
61-stage schedule on the 24 center stickers. -/
theorem physical61_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork physical61Swaps) orbitTarget q := by
  let flag := fun c : Color => decide (c = 0 ∨ c = 1)
  have hl : ∀ i : Fin 8, flag (pairTarget 0 1 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 16, flag (tailTarget i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 24,
      x.cpop.toNat = (pack (flag ∘ orbitTarget)).cpop.toNat →
      CanSolve (bitNetwork split24to8) (pack (flag ∘ orbitTarget)) x := by
    have hmask : pack (flag ∘ orbitTarget) = (255 : BitVec 24) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact split24to8_correct
  rw [physical61Swaps, colorNetwork_append, colorNetwork_append,
    colorNetwork_onLeft, colorNetwork_onRight]
  exact sort_of_split _ _ flag hl hr split24to8 (colorNetwork split8to4)
    (colorNetwork physical61TailSwaps) hc (pairNetwork_correct _ split8to4_correct 0 1 (by decide))
    physical61Tail_sorts q hq

end Rubik.Cube
