module

public import Rubik.OddHTMKernelAGPrefixRows
import Mathlib.Tactic

/-! The two short entries of the A coset have the same subgroup shifts as AG. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

def aPrefix : List (Fin 18) := [0]

def aPrefixDirectEntry (i : Fin 2) : CosetEntryWord :=
  (#v[⟨[2], []⟩, ⟨[0], [0]⟩] : Vector CosetEntryWord 2)[i.val]

private theorem aPrefixDirectEntry_checked (i : Fin 2) :
    (aPrefixDirectEntry i).check aPrefix = true := by
  fin_cases i <;> decide +kernel

private theorem aPrefixDirectEntry_shift (i : Fin 2) :
    (aPrefixDirectEntry i).shift = (agPrefixDirectEntry i).shift := by
  fin_cases i <;> decide +kernel

private theorem aPrefixDirectEntry_fits (i : Fin 2) (r : Nat)
    (ag : (agPrefixDirectEntry i).moves.length + r ≤ 18) :
    (aPrefixDirectEntry i).moves.length + r ≤ 17 := by
  have ha : (aPrefixDirectEntry i).moves.length = 1 := by fin_cases i <;> rfl
  have hag : (agPrefixDirectEntry i).moves.length = 2 := by fin_cases i <;> rfl
  omega

theorem aPrefix_solved_of_shared_rows
    (seeds : ∀ i, RowSound (agPrefixSeed i).1 (agPrefixSeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action (aPrefix.map turnAt)) 17
      (agPrefixPartialCorner i) physicalBits)
    (blocks : ∀ b, ∃ data, checkAGPrefixBlock b data = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (aPrefix.map turnAt))) : SolvedBy 17 g :=
  solvedBy_of_agPrefix_geometry aPrefixDirectEntry_checked aPrefixDirectEntry_shift
    aPrefixDirectEntry_fits seeds partialRows blocks reachable phase

theorem aPrefix_maskedRows_of_shared (wanted : Fin 40320 → Nat)
    (seeds : ∀ i, RowSound (agPrefixSeed i).1 (agPrefixSeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action (aPrefix.map turnAt)) 17
      (agPrefixPartialCorner i) (wanted (agPrefixPartialCorner i)))
    (blocks : ∀ b, ∃ data, checkAGPrefixBlock b data = true)
    (c : Fin 40320) : CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (wanted c) :=
  cosetRows_of_agPrefix_geometry aPrefixDirectEntry_checked aPrefixDirectEntry_shift
    aPrefixDirectEntry_fits seeds partialRows blocks c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
