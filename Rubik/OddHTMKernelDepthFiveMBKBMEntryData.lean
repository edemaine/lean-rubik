module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveMBKBMEntries : Vector CosetEntryWord 36 := #v[
  ⟨[15, 7, 4, 10, 14], [0, 3, 9, 0, 4, 5, 9, 1, 4, 5]⟩,
  ⟨[15, 10, 1, 10, 15], [0, 1, 3, 6, 8, 0, 1, 3, 6, 8]⟩,
  ⟨[14, 1, 10, 1, 14], []⟩,
  ⟨[15, 10, 4, 7, 14], [3, 8, 7, 8, 0, 1, 9, 2, 9, 6, 8]⟩,
  ⟨[14, 4, 10, 4, 14], [0, 3, 0, 1, 3, 1]⟩,
  ⟨[15, 7, 1, 7, 15], [0, 3, 8, 9, 6, 8, 9, 0, 8, 9]⟩,
  ⟨[15, 7, 1, 7, 17], [0, 3, 8, 9, 6, 8, 9, 0, 8]⟩,
  ⟨[14, 1, 10, 1, 12], [8]⟩,
  ⟨[15, 10, 4, 7, 12], [3, 8, 7, 8, 0, 1, 9, 2, 9, 6, 8, 9]⟩,
  ⟨[15, 10, 1, 10, 17], [0, 1, 3, 6, 9, 0, 1, 3, 6]⟩,
  ⟨[14, 1, 7, 4, 17], [0, 3, 9, 0, 4, 5, 9, 1, 4, 5, 8]⟩,
  ⟨[14, 4, 10, 4, 12], [0, 3, 0, 1, 3, 1, 8]⟩,
  ⟨[14, 4, 7, 1, 17], [3, 8, 7, 8, 0, 1, 9, 2, 9, 6]⟩,
  ⟨[15, 7, 4, 10, 12], [0, 3, 9, 0, 4, 5, 9, 1, 4, 5, 9]⟩,
  ⟨[6, 14, 1, 10, 1, 14], [0, 3, 0, 5, 0, 4, 9, 0, 8, 7, 1, 8]⟩,
  ⟨[7, 14, 4, 10, 4, 14], [0, 3, 0, 3, 8, 1, 3, 1, 8]⟩,
  ⟨[7, 14, 1, 10, 1, 14], [1, 3, 0, 6, 8, 0, 3, 1, 9]⟩,
  ⟨[8, 14, 4, 10, 4, 14], [1, 3, 0, 2, 1, 3, 9, 1, 2, 1, 9, 0, 7]⟩,
  ⟨[4, 14, 4, 10, 4, 12], [3, 0, 6, 9, 0, 6, 1, 3]⟩,
  ⟨[4, 15, 7, 1, 7, 17], [0, 1, 3, 0, 3, 8, 1, 6, 1, 6]⟩,
  ⟨[4, 15, 10, 1, 10, 17], [0, 1, 3, 0, 3, 8, 0, 6, 0, 6]⟩,
  ⟨[4, 14, 4, 10, 4, 14], [0, 4, 5, 9, 4, 5, 0, 3, 6]⟩,
  ⟨[4, 14, 1, 10, 1, 14], [0, 4, 5, 9, 2, 7, 0]⟩,
  ⟨[8, 14, 1, 10, 1, 14], [0, 8, 1, 4, 1, 8, 0, 7, 1, 7, 1, 6]⟩,
  ⟨[7, 14, 4, 10, 4, 12], [0, 3, 0, 8, 3, 1, 3, 1]⟩,
  ⟨[8, 14, 1, 10, 1, 12], [1, 4, 1, 8, 0, 7, 1, 7, 1, 6, 0]⟩,
  ⟨[4, 14, 1, 10, 1, 12], [3, 0, 6, 9, 1, 6, 0, 3]⟩,
  ⟨[6, 15, 10, 1, 10, 17], [0, 5, 8, 0, 9, 5, 8, 3, 9, 4, 0, 3]⟩,
  ⟨[8, 14, 4, 10, 4, 12], [1, 2, 1, 8, 0, 2, 9, 6, 9, 2, 0, 3]⟩,
  ⟨[7, 14, 1, 10, 1, 12], [0, 3, 0, 8, 6, 1, 6, 1]⟩,
  ⟨[7, 15, 7, 1, 7, 17], [0, 4, 5, 8, 0, 6, 8, 4, 5, 0]⟩,
  ⟨[7, 15, 10, 1, 10, 17], [0, 4, 5, 8, 0, 3, 8, 2, 7, 0]⟩,
  ⟨[6, 15, 7, 1, 7, 17], [0, 2, 1, 8, 0, 4, 8, 5, 9, 2, 7, 0]⟩,
  ⟨[6, 14, 1, 10, 1, 12], [0, 4, 0, 8, 1, 5, 1, 3, 0, 5, 0, 3]⟩,
  ⟨[8, 14, 4, 7, 1, 17], [3, 1, 2, 0, 5, 1, 4, 1, 5, 1, 2, 1]⟩,
  ⟨[8, 15, 10, 1, 10, 17], [1, 4, 0, 8, 1, 4, 8, 6, 9, 2, 1, 6]⟩
]

def depthFiveMBKBMEntry (j : Fin 36) : CosetEntryWord := depthFiveMBKBMEntries[j.val]

def depthFiveMBKBMRadius (j : Fin 36) : Nat := 20 - (depthFiveMBKBMEntry j).moves.length

theorem depthFiveMBKBMRadius_cases (j : Fin 36) :
    depthFiveMBKBMRadius j = 15 ∨ depthFiveMBKBMRadius j = 14 ∨ depthFiveMBKBMRadius j = 13 ∨ depthFiveMBKBMRadius j = 12 := by
  fin_cases j <;> decide +kernel

theorem depthFiveMBKBMEntry_fit (j : Fin 36) :
    (depthFiveMBKBMEntry j).moves.length + depthFiveMBKBMRadius j ≤ 20 := by
  fin_cases j <;> decide +kernel

def depthFiveMBKBMCornerImages : Vector (Vector (Fin 8) 8) 36 := #v[
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[2, 0, 3, 1, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 2, 3, 0, 1],
  #v[3, 2, 1, 0, 4, 5, 6, 7],
  #v[7, 5, 6, 4, 2, 3, 0, 1],
  #v[6, 1, 7, 0, 2, 5, 3, 4],
  #v[0, 7, 1, 6, 4, 3, 5, 2],
  #v[6, 1, 7, 0, 2, 5, 3, 4],
  #v[6, 7, 1, 0, 2, 3, 5, 4],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[1, 3, 0, 2, 4, 5, 6, 7],
  #v[3, 4, 1, 6, 2, 5, 0, 7],
  #v[7, 5, 0, 2, 4, 3, 6, 1],
  #v[0, 7, 1, 6, 4, 3, 5, 2],
  #v[4, 6, 3, 1, 2, 5, 0, 7],
  #v[1, 3, 6, 4, 2, 5, 0, 7],
  #v[5, 2, 7, 0, 4, 3, 6, 1],
  #v[5, 2, 7, 0, 4, 3, 6, 1],
  #v[3, 4, 1, 6, 2, 5, 0, 7],
  #v[2, 0, 5, 7, 4, 3, 6, 1],
  #v[2, 0, 5, 7, 4, 3, 6, 1],
  #v[4, 6, 3, 1, 7, 0, 5, 2],
  #v[1, 3, 6, 4, 2, 5, 0, 7]
]

def depthFiveMBKBMCornerImage (j : Fin 36) : Vector (Fin 8) 8 := depthFiveMBKBMCornerImages[j.val]

def depthFiveMBKBMCanonicalWord : List (Fin 18) := [12, 1, 10, 1, 12]

def depthFiveMBKBMCanonicalKey : ValidJobKey := validWordKey (depthFiveMBKBMCanonicalWord.map turnAt)

theorem depthFiveMBKBMCanonicalKey_mem : depthFiveMBKBMCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMBKBMCanonicalWord) (by decide +kernel)

theorem depthFiveMBKBMCanonicalKey_rank : depthFiveMBKBMCanonicalKey.rank.val = 4478976 :=
  rank_of_checked_address (w := depthFiveMBKBMCanonicalWord) (by decide +kernel)

theorem depthFiveMBKBMCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveMBKBMBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveMBKBMCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveMBKBMBase)
    (target := depthFiveMBKBMCanonicalWord) (axis := 0) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
