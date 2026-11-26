module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFiveMHBNGRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveMHBNGEntries : Vector CosetEntryWord 42 := #v[
  ⟨[6, 16, 1, 7, 17], [3, 0, 8, 6, 8, 1, 6, 9]⟩,
  ⟨[8, 16, 1, 7, 15], [0, 3, 8, 0, 8, 6, 1, 3, 8, 6, 8, 3]⟩,
  ⟨[6, 13, 1, 7, 12], [0, 8, 0, 8, 0, 8]⟩,
  ⟨[8, 13, 1, 7, 14], []⟩,
  ⟨[6, 13, 4, 10, 17], [3, 0, 8, 6, 9, 0, 3, 9]⟩,
  ⟨[8, 13, 4, 10, 15], [3, 8, 7, 8, 0, 1, 9, 2, 9, 6, 8]⟩,
  ⟨[8, 16, 1, 7, 17], [0, 3, 9, 1, 2, 7, 8, 0, 2, 7, 9]⟩,
  ⟨[6, 16, 4, 10, 12], [0, 8, 0, 9, 1, 8]⟩,
  ⟨[8, 16, 4, 10, 14], [0, 8, 9, 1]⟩,
  ⟨[8, 13, 1, 7, 12], [8]⟩,
  ⟨[6, 13, 1, 7, 14], [0, 8, 0, 8, 0]⟩,
  ⟨[8, 16, 4, 10, 12], [0, 8, 9, 1, 8]⟩,
  ⟨[6, 16, 4, 10, 14], [0, 8, 0, 9, 1]⟩,
  ⟨[6, 16, 1, 7, 15], [3, 0, 9, 3, 8, 0, 3]⟩,
  ⟨[6, 13, 4, 10, 15], [3, 0, 9, 3, 9, 1, 6]⟩,
  ⟨[8, 13, 4, 10, 17], [3, 8, 7, 8, 0, 1, 9, 2, 9, 6]⟩,
  ⟨[6, 14, 15, 7, 4, 17], [0, 3, 8, 0, 9, 6, 8, 9, 0, 8]⟩,
  ⟨[6, 15, 14, 10, 1, 14], [3, 0, 1, 8, 6, 8, 6]⟩,
  ⟨[8, 17, 12, 10, 1, 15], [0, 8, 3, 9, 1, 8, 6, 9]⟩,
  ⟨[8, 14, 15, 7, 4, 17], [0, 9, 3, 9, 0, 8, 6]⟩,
  ⟨[6, 14, 15, 10, 1, 12], [3, 0, 1, 8, 6, 8, 6, 9]⟩,
  ⟨[6, 12, 17, 10, 1, 17], [0, 3, 8, 0, 8, 3, 8, 9, 1, 8]⟩,
  ⟨[8, 14, 15, 10, 1, 12], [0, 3, 6, 8, 0, 3, 9, 0, 3, 9, 3]⟩,
  ⟨[6, 17, 12, 10, 1, 15], [0, 3, 9, 1, 8, 6, 8, 9, 0]⟩,
  ⟨[8, 17, 12, 7, 4, 12], [0, 3, 6, 9, 1, 3, 9, 1, 3, 9, 3]⟩,
  ⟨[11, 6, 13, 4, 10, 17], [3, 0, 9, 3, 5, 9, 1, 6, 8]⟩,
  ⟨[9, 6, 16, 1, 7, 15], [3, 0, 9, 3, 7, 8, 0, 3]⟩,
  ⟨[6, 14, 15, 7, 4, 15], [0, 3, 9, 1, 9, 3, 8, 9, 1]⟩,
  ⟨[8, 17, 12, 7, 4, 14], [0, 3, 6, 8, 0, 3, 8, 1, 6, 8, 3, 8]⟩,
  ⟨[8, 14, 15, 7, 4, 15], [0, 8, 3, 8, 0, 9, 6, 8]⟩,
  ⟨[9, 8, 13, 1, 7, 14], [3, 0, 8, 7, 8, 0, 3]⟩,
  ⟨[11, 6, 13, 1, 7, 12], [3, 1, 9, 5, 1, 9, 1, 2, 5, 9, 3]⟩,
  ⟨[6, 17, 12, 7, 4, 14], [3, 0, 1, 8, 6, 9, 3]⟩,
  ⟨[8, 15, 14, 10, 1, 14], [0, 3, 6, 8, 0, 3, 9, 0, 3, 9, 3, 9]⟩,
  ⟨[6, 17, 12, 7, 4, 12], [3, 0, 1, 8, 6, 9, 3, 9]⟩,
  ⟨[9, 8, 16, 1, 7, 15], [4, 7, 0, 6, 0, 1, 8, 1, 5, 8, 0, 6]⟩,
  ⟨[8, 12, 17, 10, 1, 17], [0, 8, 3, 9, 1, 8, 6]⟩,
  ⟨[11, 6, 16, 1, 7, 17], [3, 0, 9, 3, 5, 8, 0, 3, 8]⟩,
  ⟨[11, 8, 13, 4, 10, 17], [3, 1, 3, 6, 9, 2, 8, 1, 8, 9, 3]⟩,
  ⟨[11, 8, 13, 1, 7, 12], [3, 0, 8, 5, 8, 0, 3, 8]⟩,
  ⟨[9, 8, 16, 4, 10, 14], [3, 0, 8, 7, 9, 1, 6]⟩,
  ⟨[9, 6, 16, 4, 10, 14], [0, 1, 3, 1, 8, 0, 1, 7, 9, 1, 6, 9]⟩
]

def depthFiveMHBNGEntry (j : Fin 42) : CosetEntryWord := depthFiveMHBNGEntries[j.val]

def depthFiveMHBNGRadius (j : Fin 42) : Nat := 20 - (depthFiveMHBNGEntry j).moves.length

theorem depthFiveMHBNGRadius_cases (j : Fin 42) :
    depthFiveMHBNGRadius j = 15 ∨ depthFiveMHBNGRadius j = 14 ∨ depthFiveMHBNGRadius j = 13 ∨ depthFiveMHBNGRadius j = 12 := by
  fin_cases j <;> decide +kernel

theorem depthFiveMHBNGEntry_fit (j : Fin 42) :
    (depthFiveMHBNGEntry j).moves.length + depthFiveMHBNGRadius j ≤ 20 := by
  fin_cases j <;> decide +kernel

def depthFiveMHBNGCornerImages : Vector (Vector (Fin 8) 8) 42 := #v[
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[1, 2, 5, 0, 3, 6, 7, 4],
  #v[1, 2, 5, 0, 3, 6, 7, 4],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[4, 1, 0, 3, 6, 5, 2, 7],
  #v[2, 1, 6, 3, 0, 5, 4, 7],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[1, 4, 5, 6, 3, 0, 7, 2],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[7, 4, 3, 6, 5, 0, 1, 2],
  #v[1, 4, 5, 6, 3, 0, 7, 2],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[2, 1, 6, 3, 0, 5, 4, 7]
]

def depthFiveMHBNGCornerImage (j : Fin 42) : Vector (Fin 8) 8 := depthFiveMHBNGCornerImages[j.val]

def depthFiveMHBNGCanonicalWord : List (Fin 18) := [17, 10, 1, 16, 11]

def depthFiveMHBNGCanonicalKey : ValidJobKey := validWordKey (depthFiveMHBNGCanonicalWord.map turnAt)

theorem depthFiveMHBNGCanonicalKey_mem : depthFiveMHBNGCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMHBNGCanonicalWord) (by decide +kernel)

theorem depthFiveMHBNGCanonicalKey_rank : depthFiveMHBNGCanonicalKey.rank.val = 116455401 :=
  rank_of_checked_address (w := depthFiveMHBNGCanonicalWord) (by decide +kernel)

theorem depthFiveMHBNGCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveMHBNGBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveMHBNGCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveMHBNGBase)
    (target := depthFiveMHBNGCanonicalWord) (axis := 1) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
