module

public import Rubik.OddHTMKernelDepthFourCanonical
import Mathlib.Tactic

/-! The MDMLM coset has eight entries within five turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def depthFiveMDMLMBase : List (Fin 18) := [12, 3, 12, 11, 12]

def depthFiveMDMLMEntry (i : Fin 8) : CosetEntryWord :=
  (#v[
    ⟨[14, 9, 14, 5, 14], []⟩,
    ⟨[12, 9, 14, 5, 14], [4, 8, 7, 8, 5, 8, 2]⟩,
    ⟨[14, 9, 14, 5, 12], [8]⟩,
    ⟨[12, 9, 14, 5, 12], [8, 5, 0, 7, 0, 4, 8, 2]⟩,
    ⟨[14, 4, 17, 5, 17], [9, 5, 1, 8]⟩,
    ⟨[12, 4, 17, 5, 17], [9, 4, 9, 1, 5, 8, 2, 0, 4, 8, 2]⟩,
    ⟨[14, 4, 17, 5, 15], [5, 1, 8]⟩,
    ⟨[12, 4, 17, 5, 15], [4, 9, 1, 5, 8, 2, 0, 4, 8, 2]⟩
  ] : Vector CosetEntryWord 8)[i.val]

theorem depthFiveMDMLMEntry_checked (i : Fin 8) :
    (depthFiveMDMLMEntry i).check depthFiveMDMLMBase = true := by
  fin_cases i <;> decide +kernel

theorem depthFiveMDMLMEntry_length (i : Fin 8) : (depthFiveMDMLMEntry i).moves.length = 5 := by
  fin_cases i <;> decide +kernel

def depthFiveMDMLMCanonicalWord : List (Fin 18) := [17, 3, 17, 6, 17]

def depthFiveMDMLMCanonicalKey : ValidJobKey := validWordKey (depthFiveMDMLMCanonicalWord.map turnAt)

theorem depthFiveMDMLMCanonicalKey_mem : depthFiveMDMLMCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMDMLMCanonicalWord) (by decide +kernel)

theorem depthFiveMDMLMCanonicalKey_rank : depthFiveMDMLMCanonicalKey.rank.val = 399912388 :=
  rank_of_checked_address (w := depthFiveMDMLMCanonicalWord) (by decide +kernel)

theorem depthFiveMDMLMCanonicalKey_solved
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (depthFiveMDMLMBase.map turnAt)) →
      SolvedBy 20 g)
    (w : List Turn) (same : validWordKey w = depthFiveMDMLMCanonicalKey) :
    SolvedBy 20 (eval action w) :=
  solve_of_axial_record (axis := 1) (by decide +kernel) cover w same

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
