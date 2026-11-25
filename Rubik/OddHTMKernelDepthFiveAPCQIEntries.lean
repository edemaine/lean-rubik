module

public import Rubik.OddHTMKernelDepthFourCanonical
import Mathlib.Tactic

/-! The five APCQI cosets use the same thirteen subgroup adjustments. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def depthFiveAPCQIBase (i : Fin 5) : List (Fin 18) :=
  (#v[[0, 15, 2, 16, 8], [0, 15, 2, 13, 16], [0, 15, 2, 16, 6], [0, 15, 2, 16, 1], [0, 15, 2, 16, 7]] : Vector (List (Fin 18)) 5)[i.val]

def depthFiveAPCQIShift (j : Fin 13) : List (Fin 10) :=
  (#v[[], [0], [9, 7], [1, 9, 7], [9, 4, 0, 2, 1, 4, 0, 2, 9], [0, 9, 4, 0, 2, 1, 4, 0, 2, 9], [9, 7, 9, 5, 8, 7, 9], [1, 4, 1, 2, 8, 4, 1, 7, 9, 0, 2], [1, 9, 7, 9, 5, 8, 7, 9], [4, 1, 2, 8, 4, 1, 7, 9, 0, 2], [8, 5, 0, 7, 0, 8, 2, 0, 4, 8, 0], [8, 7, 9, 5, 8, 7, 9, 5, 8, 0], [8, 1, 6, 8, 0, 6, 0, 8, 0, 5]] : Vector (List (Fin 10)) 13)[j.val]

def depthFiveAPCQIEntryBound (j : Fin 13) : Nat :=
  (#v[5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 8] : Vector Nat 13)[j.val]

def depthFiveAPCQIEntryWords : Vector (Vector (List (Fin 18)) 13) 5 := #v[
  #v[[0, 15, 2, 16, 8], [2, 15, 2, 16, 8], [3, 15, 5, 8, 11], [5, 15, 5, 8, 11], [0, 15, 2, 16, 4, 8], [2, 15, 2, 16, 4, 8], [3, 15, 5, 13, 8, 11], [3, 15, 5, 11, 4, 8], [5, 15, 5, 13, 8, 11], [5, 15, 5, 11, 4, 8], [0, 15, 0, 13, 1, 16, 8], [2, 15, 0, 13, 1, 16, 8], [0, 5, 16, 0, 15, 5, 8, 11]],
  #v[[0, 15, 2, 13, 16], [2, 15, 2, 13, 16], [3, 15, 5, 11, 13], [5, 15, 5, 11, 13], [0, 15, 2, 16, 4, 13], [2, 15, 2, 16, 4, 13], [3, 15, 5, 13, 11, 13], [3, 15, 5, 11, 4, 13], [5, 15, 5, 13, 11, 13], [5, 15, 5, 11, 4, 13], [0, 15, 0, 13, 1, 13, 16], [2, 15, 0, 13, 1, 13, 16], [0, 5, 16, 0, 15, 5, 11, 13]],
  #v[[0, 15, 2, 16, 6], [2, 15, 2, 16, 6], [3, 15, 5, 6, 11], [5, 15, 5, 6, 11], [0, 15, 2, 16, 4, 6], [2, 15, 2, 16, 4, 6], [3, 15, 5, 13, 6, 11], [3, 15, 5, 11, 4, 6], [5, 15, 5, 13, 6, 11], [5, 15, 5, 11, 4, 6], [0, 15, 0, 13, 1, 16, 6], [2, 15, 0, 13, 1, 16, 6], [0, 5, 16, 0, 15, 5, 6, 11]],
  #v[[0, 15, 2, 16, 1], [2, 15, 2, 16, 1], [3, 15, 5, 11, 1], [5, 15, 5, 11, 1], [0, 15, 2, 16, 1, 4], [2, 15, 2, 16, 1, 4], [3, 15, 5, 13, 11, 1], [3, 15, 5, 11, 1, 4], [5, 15, 5, 13, 11, 1], [5, 15, 5, 11, 1, 4], [0, 15, 0, 13, 1, 16, 1], [2, 15, 0, 13, 1, 16, 1], [0, 5, 16, 0, 15, 5, 11, 1]],
  #v[[0, 15, 2, 16, 7], [2, 15, 2, 16, 7], [3, 15, 5, 7, 11], [5, 15, 5, 7, 11], [0, 15, 2, 16, 4, 7], [2, 15, 2, 16, 4, 7], [3, 15, 5, 13, 7, 11], [3, 15, 5, 11, 4, 7], [5, 15, 5, 13, 7, 11], [5, 15, 5, 11, 4, 7], [0, 15, 0, 13, 1, 16, 7], [2, 15, 0, 13, 1, 16, 7], [0, 5, 16, 0, 15, 5, 7, 11]]
]

def depthFiveAPCQIEntry (i : Fin 5) (j : Fin 13) : CosetEntryWord :=
  ⟨depthFiveAPCQIEntryWords[i.val][j.val].reverse.map inverseCode, depthFiveAPCQIShift j⟩

theorem depthFiveAPCQIEntry_checked (i : Fin 5) (j : Fin 13) :
    (depthFiveAPCQIEntry i j).check (depthFiveAPCQIBase i) = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem depthFiveAPCQIEntry_fits (i : Fin 5) (j : Fin 13) :
    (depthFiveAPCQIEntry i j).moves.length ≤ depthFiveAPCQIEntryBound j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

structure DepthFiveAPCQICanonicalEntry where
  axis : Fin 16
  address : Nat
  word : List (Fin 18)

def depthFiveAPCQICanonicalEntry (i : Fin 5) : DepthFiveAPCQICanonicalEntry :=
  (#v[
    ⟨6, 14077889, [17, 2, 15, 1, 9]⟩,
    ⟨13, 13448838, [2, 17, 0, 13, 16]⟩,
    ⟨15, 5345307, [14, 0, 12, 1, 9]⟩,
    ⟨13, 6720921, [2, 17, 0, 16, 1]⟩,
    ⟨1, 4505442, [0, 14, 2, 13, 10]⟩
  ] : Vector DepthFiveAPCQICanonicalEntry 5)[i.val]

def depthFiveAPCQICanonicalKey (i : Fin 5) : ValidJobKey :=
  validWordKey ((depthFiveAPCQICanonicalEntry i).word.map turnAt)

theorem depthFiveAPCQICanonicalKey_mem (i : Fin 5) : depthFiveAPCQICanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (depthFiveAPCQICanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFiveAPCQICanonicalKey_rank (i : Fin 5) :
    (depthFiveAPCQICanonicalKey i).rank.val = (depthFiveAPCQICanonicalEntry i).address :=
  rank_of_checked_address (w := (depthFiveAPCQICanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFiveAPCQICanonicalKey_solved {i : Fin 5}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action ((depthFiveAPCQIBase i).map turnAt)) →
      SolvedBy 20 g)
    (w : List Turn) (same : validWordKey w = depthFiveAPCQICanonicalKey i) :
    SolvedBy 20 (eval action w) :=
  solve_of_axial_record (axis := (depthFiveAPCQICanonicalEntry i).axis)
    (by fin_cases i <;> decide +kernel) cover w same

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
