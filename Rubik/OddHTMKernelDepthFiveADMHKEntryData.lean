module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFiveADMHKRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveADMHKEntries : Vector CosetEntryWord 56 := #v[
  ⟨[10, 7, 14, 5, 2], []⟩,
  ⟨[7, 10, 14, 0, 3], [0, 1]⟩,
  ⟨[10, 7, 12, 2, 5], [0, 3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[7, 10, 12, 3, 0], [0, 3, 1, 8, 1, 3, 1, 8, 3]⟩,
  ⟨[4, 1, 17, 5, 2], [0, 1, 4, 8, 0, 1, 8, 6, 0, 1, 2]⟩,
  ⟨[1, 4, 17, 0, 3], [4, 8, 0, 1, 8, 6, 0, 1, 2]⟩,
  ⟨[1, 4, 15, 2, 5], [7, 8, 3, 0, 8, 0, 4, 9, 0, 8, 7, 8, 4]⟩,
  ⟨[4, 1, 15, 3, 0], [0, 4, 8, 4, 1, 5, 0, 5, 9, 4, 1, 8, 9, 5]⟩,
  ⟨[10, 7, 14, 3, 2], [1]⟩,
  ⟨[10, 7, 12, 0, 5], [3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[10, 7, 12, 3, 2], [3, 1, 8, 1, 3, 1, 8, 3]⟩,
  ⟨[10, 7, 14, 0, 5], [0]⟩,
  ⟨[4, 1, 17, 3, 2], [0, 4, 8, 0, 1, 8, 6, 0, 1, 2]⟩,
  ⟨[1, 4, 15, 0, 5], [4, 8, 1, 4, 8, 1, 9, 4, 1, 9, 4, 9, 1]⟩,
  ⟨[4, 1, 15, 3, 2], [4, 8, 4, 1, 5, 0, 5, 9, 4, 1, 8, 9, 5]⟩,
  ⟨[1, 4, 17, 0, 5], [1, 4, 8, 0, 1, 8, 6, 0, 1, 2]⟩,
  ⟨[4, 1, 17, 10, 5, 2], [0, 3, 8, 1, 9, 6, 1, 4, 8, 9, 3, 0, 1, 7]⟩,
  ⟨[1, 4, 17, 7, 0, 3], [0, 3, 8, 1, 9, 6, 0, 4, 0, 1, 3, 8, 9, 7]⟩,
  ⟨[1, 4, 15, 10, 2, 5], [0, 4, 0, 8, 7, 0, 8, 1, 7, 9, 0, 5, 8]⟩,
  ⟨[4, 1, 15, 7, 3, 0], [0, 3, 0, 8, 0, 3, 1, 7, 0, 1, 8, 9, 4]⟩,
  ⟨[17, 10, 7, 14, 5, 2], [2, 8, 9, 5, 8, 9, 4]⟩,
  ⟨[17, 7, 10, 14, 0, 3], [0, 1, 2, 8, 9, 5, 8, 9, 4]⟩,
  ⟨[15, 10, 7, 12, 2, 5], [0, 4, 9, 5, 9, 0, 9, 5, 1, 5, 1, 9, 4]⟩,
  ⟨[15, 7, 10, 12, 3, 0], [0, 4, 1, 4, 9, 0, 9, 4, 9, 5, 0, 9, 4]⟩,
  ⟨[16, 10, 7, 14, 5, 2], [4, 8, 9, 6, 8, 9, 2]⟩,
  ⟨[16, 7, 10, 14, 0, 3], [0, 1, 4, 8, 9, 6, 8, 9, 2]⟩,
  ⟨[16, 10, 7, 12, 2, 5], [0, 3, 8, 0, 9, 6, 1, 9]⟩,
  ⟨[16, 7, 10, 12, 3, 0], [0, 3, 8, 1, 9, 6, 0, 9]⟩,
  ⟨[15, 10, 7, 14, 5, 2], [2, 8, 9, 7, 8, 9, 4]⟩,
  ⟨[15, 7, 10, 14, 0, 3], [0, 1, 2, 8, 9, 7, 8, 9, 4]⟩,
  ⟨[17, 10, 7, 12, 2, 5], [2, 0, 3, 8, 0, 9, 6, 1, 7, 8, 9, 4, 8]⟩,
  ⟨[17, 7, 10, 12, 3, 0], [7, 0, 3, 9, 0, 9, 3, 1, 5, 8, 9, 2, 9]⟩,
  ⟨[10, 7, 14, 7, 3, 2], [8, 0, 3, 1, 9, 0, 6, 9]⟩,
  ⟨[7, 10, 14, 10, 2, 3], [8, 1, 3, 0, 9, 0, 3, 8]⟩,
  ⟨[10, 7, 12, 7, 0, 5], [3, 1, 8, 1, 3, 0, 3]⟩,
  ⟨[7, 10, 12, 10, 5, 0], [3, 1, 9, 0, 6, 1, 3]⟩,
  ⟨[17, 10, 7, 14, 3, 2], [1, 2, 8, 9, 5, 8, 9, 4]⟩,
  ⟨[15, 10, 7, 12, 0, 5], [4, 9, 5, 9, 0, 9, 5, 1, 5, 1, 9, 4]⟩,
  ⟨[15, 10, 7, 14, 3, 2], [1, 2, 8, 9, 7, 8, 9, 4]⟩,
  ⟨[17, 10, 7, 12, 0, 5], [3, 1, 4, 8, 6, 1, 8, 3, 1, 4, 8, 0, 5]⟩,
  ⟨[4, 1, 17, 10, 5, 0], [3, 8, 1, 9, 6, 1, 4, 8, 9, 3, 0, 1, 7]⟩,
  ⟨[1, 4, 17, 7, 0, 5], [3, 8, 0, 9, 6, 1, 4, 0, 1, 3, 8, 9, 7]⟩,
  ⟨[1, 4, 15, 10, 2, 3], [3, 0, 9, 1, 6, 0, 7, 0, 1, 8, 9, 4]⟩,
  ⟨[4, 1, 15, 7, 3, 2], [3, 0, 8, 0, 3, 1, 7, 0, 1, 8, 9, 4]⟩,
  ⟨[17, 10, 7, 14, 5, 0], [0, 2, 8, 9, 5, 8, 9, 4]⟩,
  ⟨[15, 10, 7, 12, 2, 3], [4, 1, 4, 9, 0, 9, 4, 9, 5, 0, 9, 4]⟩,
  ⟨[15, 10, 7, 14, 5, 0], [0, 2, 8, 9, 7, 8, 9, 4]⟩,
  ⟨[17, 10, 7, 12, 2, 3], [7, 0, 7, 0, 1, 9, 2, 9, 7, 9, 2, 9, 6]⟩,
  ⟨[10, 7, 14, 7, 3, 0], [0, 8, 0, 3, 1, 9, 0, 6, 9]⟩,
  ⟨[7, 10, 14, 10, 2, 5], [0, 8, 0, 3, 1, 9, 1, 3, 8]⟩,
  ⟨[10, 7, 12, 7, 0, 3], [0, 3, 0, 8, 0, 3, 1, 3]⟩,
  ⟨[7, 10, 12, 10, 5, 2], [0, 3, 1, 9, 0, 6, 1, 3]⟩,
  ⟨[4, 1, 17, 10, 3, 0], [0, 3, 8, 0, 9, 6, 0, 4, 8, 9, 3, 0, 1, 7]⟩,
  ⟨[1, 4, 17, 7, 2, 5], [0, 3, 8, 0, 9, 6, 1, 4, 0, 1, 3, 8, 9, 7]⟩,
  ⟨[1, 4, 15, 10, 0, 3], [0, 3, 0, 9, 1, 6, 0, 7, 0, 1, 8, 9, 4]⟩,
  ⟨[4, 1, 15, 7, 5, 2], [0, 3, 1, 8, 1, 3, 0, 7, 0, 1, 8, 9, 4]⟩
]

def depthFiveADMHKEntry (j : Fin 56) : CosetEntryWord := depthFiveADMHKEntries[j.val]

def depthFiveADMHKRadius (j : Fin 56) : Nat := 20 - (depthFiveADMHKEntry j).moves.length

theorem depthFiveADMHKRadius_cases (j : Fin 56) :
    depthFiveADMHKRadius j = 15 ∨ depthFiveADMHKRadius j = 14 := by
  fin_cases j <;> decide +kernel

theorem depthFiveADMHKEntry_fit (j : Fin 56) :
    (depthFiveADMHKEntry j).moves.length + depthFiveADMHKRadius j ≤ 20 := by
  fin_cases j <;> decide +kernel

def depthFiveADMHKCornerImages : Vector (Vector (Fin 8) 8) 56 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[3, 2, 4, 5, 7, 6, 0, 1],
  #v[1, 5, 6, 2, 0, 4, 7, 3],
  #v[2, 6, 5, 1, 3, 7, 4, 0],
  #v[4, 0, 6, 2, 5, 1, 7, 3],
  #v[7, 3, 5, 1, 6, 2, 4, 0],
  #v[3, 2, 1, 0, 4, 5, 6, 7],
  #v[0, 1, 4, 5, 7, 6, 3, 2],
  #v[3, 2, 7, 6, 4, 5, 0, 1],
  #v[0, 1, 2, 3, 7, 6, 5, 4],
  #v[2, 5, 6, 1, 3, 4, 7, 0],
  #v[7, 0, 5, 2, 6, 1, 4, 3],
  #v[4, 3, 6, 1, 5, 2, 7, 0],
  #v[1, 6, 5, 2, 0, 7, 4, 3],
  #v[7, 3, 6, 2, 0, 4, 1, 5],
  #v[2, 6, 3, 7, 5, 1, 4, 0],
  #v[4, 0, 6, 2, 3, 7, 1, 5],
  #v[1, 5, 3, 7, 6, 2, 4, 0],
  #v[0, 1, 3, 7, 4, 5, 2, 6],
  #v[3, 2, 0, 4, 7, 6, 1, 5],
  #v[0, 1, 3, 7, 4, 5, 2, 6],
  #v[3, 2, 0, 4, 7, 6, 1, 5],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[3, 2, 4, 5, 7, 6, 0, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[0, 1, 6, 2, 4, 5, 7, 3],
  #v[3, 2, 5, 1, 7, 6, 4, 0],
  #v[0, 1, 6, 2, 4, 5, 7, 3],
  #v[3, 2, 5, 1, 7, 6, 4, 0],
  #v[6, 2, 4, 0, 1, 5, 3, 7],
  #v[3, 7, 1, 5, 4, 0, 6, 2],
  #v[5, 1, 4, 0, 2, 6, 3, 7],
  #v[0, 4, 1, 5, 7, 3, 6, 2],
  #v[3, 2, 0, 7, 4, 5, 1, 6],
  #v[0, 1, 3, 4, 7, 6, 2, 5],
  #v[3, 2, 6, 1, 4, 5, 7, 0],
  #v[0, 1, 5, 2, 7, 6, 4, 3],
  #v[4, 3, 5, 2, 0, 7, 1, 6],
  #v[1, 6, 0, 7, 5, 2, 4, 3],
  #v[4, 3, 6, 1, 0, 7, 2, 5],
  #v[1, 6, 3, 4, 5, 2, 7, 0],
  #v[0, 1, 3, 4, 7, 6, 2, 5],
  #v[3, 2, 0, 7, 4, 5, 1, 6],
  #v[0, 1, 5, 2, 7, 6, 4, 3],
  #v[3, 2, 6, 1, 4, 5, 7, 0],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[5, 2, 4, 3, 1, 6, 0, 7],
  #v[0, 7, 1, 6, 4, 3, 5, 2],
  #v[4, 0, 5, 1, 3, 7, 2, 6],
  #v[1, 5, 0, 4, 6, 2, 7, 3],
  #v[7, 3, 5, 1, 0, 4, 2, 6],
  #v[2, 6, 0, 4, 5, 1, 7, 3]
]

def depthFiveADMHKCornerImage (j : Fin 56) : Vector (Fin 8) 8 := depthFiveADMHKCornerImages[j.val]

def depthFiveADMHKCanonicalWord : List (Fin 18) := [0, 3, 17, 10, 7]

def depthFiveADMHKCanonicalKey : ValidJobKey := validWordKey (depthFiveADMHKCanonicalWord.map turnAt)

theorem depthFiveADMHKCanonicalKey_mem : depthFiveADMHKCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveADMHKCanonicalWord) (by decide +kernel)

theorem depthFiveADMHKCanonicalKey_rank : depthFiveADMHKCanonicalKey.rank.val = 1410210311 :=
  rank_of_checked_address (w := depthFiveADMHKCanonicalWord) (by decide +kernel)

theorem depthFiveADMHKCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveADMHKBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveADMHKCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveADMHKBase)
    (target := depthFiveADMHKCanonicalWord) (axis := 1) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
