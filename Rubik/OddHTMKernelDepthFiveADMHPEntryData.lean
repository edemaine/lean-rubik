module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFiveADMHPRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveADMHPEntries : Vector CosetEntryWord 27 := #v[
  ⟨[12, 4, 15, 5, 2], [8, 0, 1, 3, 0, 3, 9, 6, 0, 6]⟩,
  ⟨[17, 7, 14, 5, 0], [0]⟩,
  ⟨[12, 4, 15, 3, 2], [1, 8, 0, 1, 3, 0, 3, 9, 6, 0, 6]⟩,
  ⟨[17, 7, 14, 5, 2], []⟩,
  ⟨[12, 4, 15, 3, 0], [0, 1, 8, 0, 1, 3, 0, 3, 9, 6, 0, 6]⟩,
  ⟨[17, 7, 12, 3, 2], [3, 1, 8, 1, 3, 1, 8, 3]⟩,
  ⟨[17, 7, 14, 3, 0], [0, 1]⟩,
  ⟨[17, 7, 14, 3, 2], [1]⟩,
  ⟨[12, 4, 15, 5, 0], [0, 8, 0, 1, 3, 0, 3, 9, 6, 0, 6]⟩,
  ⟨[17, 7, 12, 3, 0], [0, 3, 1, 8, 1, 3, 1, 8, 3]⟩,
  ⟨[17, 7, 12, 5, 0], [3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[17, 7, 12, 5, 2], [0, 3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[17, 7, 14, 10, 3, 0], [0, 8, 1, 3, 0, 9, 0, 3, 8]⟩,
  ⟨[17, 7, 14, 7, 3, 0], [0, 8, 0, 3, 1, 9, 0, 6, 9]⟩,
  ⟨[10, 17, 7, 12, 5, 0], [0, 4, 8, 4, 1, 8, 4, 1, 4, 1, 8, 1, 3]⟩,
  ⟨[17, 7, 14, 10, 5, 2], [0, 8, 0, 3, 1, 9, 1, 3, 8]⟩,
  ⟨[12, 4, 17, 7, 5, 2], [0, 4, 5, 8, 0, 8, 6, 8, 4, 5]⟩,
  ⟨[10, 17, 7, 12, 5, 2], [4, 8, 4, 1, 8, 4, 1, 4, 1, 8, 1, 3]⟩,
  ⟨[17, 7, 14, 7, 5, 2], [0, 8, 1, 3, 0, 9, 1, 6, 9]⟩,
  ⟨[12, 4, 17, 7, 5, 0], [4, 5, 8, 0, 8, 6, 8, 4, 5]⟩,
  ⟨[10, 17, 7, 14, 5, 2], [2, 9, 5, 8, 7, 9, 4]⟩,
  ⟨[12, 4, 17, 7, 3, 2], [3, 0, 8, 0, 2, 7, 9, 4, 5]⟩,
  ⟨[1, 17, 7, 14, 3, 0], [0, 6, 1, 5, 8, 0, 5, 1, 7, 0, 8, 7]⟩,
  ⟨[10, 17, 7, 12, 3, 0], [5, 9, 5, 1, 9, 5, 1, 5, 0, 8, 1, 3]⟩,
  ⟨[10, 17, 7, 14, 5, 0], [0, 2, 9, 5, 8, 7, 9, 4]⟩,
  ⟨[10, 17, 7, 14, 3, 0], [0, 1, 2, 9, 5, 8, 7, 9, 4]⟩,
  ⟨[10, 17, 7, 14, 3, 2], [1, 2, 9, 5, 8, 7, 9, 4]⟩
]

def depthFiveADMHPEntry (j : Fin 27) : CosetEntryWord := depthFiveADMHPEntries[j.val]

def depthFiveADMHPRadius (j : Fin 27) : Nat := 20 - (depthFiveADMHPEntry j).moves.length

theorem depthFiveADMHPRadius_cases (j : Fin 27) :
    depthFiveADMHPRadius j = 15 ∨ depthFiveADMHPRadius j = 14 ∨ depthFiveADMHPRadius j = 13 ∨ depthFiveADMHPRadius j = 12 := by
  fin_cases j <;> decide +kernel

theorem depthFiveADMHPEntry_fit (j : Fin 27) :
    (depthFiveADMHPEntry j).moves.length + depthFiveADMHPRadius j ≤ 20 := by
  fin_cases j <;> decide +kernel

def depthFiveADMHPCornerImages : Vector (Vector (Fin 8) 8) 27 := #v[
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 7, 6, 5, 4],
  #v[5, 4, 7, 6, 2, 3, 0, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[3, 2, 7, 6, 4, 5, 0, 1],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[3, 2, 1, 0, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 1, 0, 3, 2],
  #v[3, 2, 4, 5, 7, 6, 0, 1],
  #v[0, 1, 4, 5, 7, 6, 3, 2],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[0, 4, 1, 2, 7, 6, 3, 5],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[6, 1, 7, 0, 2, 5, 3, 4],
  #v[0, 7, 1, 2, 4, 5, 3, 6],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[5, 1, 4, 0, 2, 6, 3, 7],
  #v[0, 2, 1, 7, 4, 5, 6, 3],
  #v[6, 2, 7, 3, 1, 5, 0, 4],
  #v[2, 3, 1, 6, 7, 0, 5, 4],
  #v[3, 4, 2, 1, 7, 6, 0, 5],
  #v[0, 2, 1, 4, 7, 6, 5, 3],
  #v[3, 1, 2, 4, 7, 6, 5, 0],
  #v[3, 1, 2, 7, 4, 5, 6, 0]
]

def depthFiveADMHPCornerImage (j : Fin 27) : Vector (Fin 8) 8 := depthFiveADMHPCornerImages[j.val]

def depthFiveADMHPCanonicalWord : List (Fin 18) := [0, 3, 17, 10, 14]

def depthFiveADMHPCanonicalKey : ValidJobKey := validWordKey (depthFiveADMHPCanonicalWord.map turnAt)

theorem depthFiveADMHPCanonicalKey_mem : depthFiveADMHPCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveADMHPCanonicalWord) (by decide +kernel)

theorem depthFiveADMHPCanonicalKey_rank : depthFiveADMHPCanonicalKey.rank.val = 1409932562 :=
  rank_of_checked_address (w := depthFiveADMHPCanonicalWord) (by decide +kernel)

theorem depthFiveADMHPCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveADMHPBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveADMHPCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveADMHPBase)
    (target := depthFiveADMHPCanonicalWord) (axis := 1) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
