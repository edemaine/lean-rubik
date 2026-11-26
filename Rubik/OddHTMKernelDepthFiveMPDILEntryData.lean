module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFiveMPDILRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveMPDILEntries : Vector CosetEntryWord 52 := #v[
  ⟨[9, 6, 5, 17, 14], []⟩,
  ⟨[9, 6, 3, 15, 14], [3, 9, 0, 8, 6, 8, 0, 3]⟩,
  ⟨[6, 9, 3, 17, 12], [3, 8, 0, 9, 6, 9, 0, 3]⟩,
  ⟨[6, 9, 5, 17, 12], [8]⟩,
  ⟨[6, 9, 5, 15, 12], [8, 9]⟩,
  ⟨[6, 9, 3, 15, 12], [3, 8, 0, 9, 3, 8, 1, 8, 6]⟩,
  ⟨[9, 6, 5, 15, 14], [9]⟩,
  ⟨[9, 6, 3, 17, 14], [3, 0, 8, 3, 9, 1, 8, 6, 9]⟩,
  ⟨[6, 9, 3, 7, 17, 12], [3, 9, 1, 9, 3, 8, 3]⟩,
  ⟨[9, 6, 5, 7, 17, 14], [0, 3, 8, 0, 8, 3, 8, 0, 8]⟩,
  ⟨[9, 6, 3, 10, 15, 14], [3, 8, 0, 9, 6, 8, 3]⟩,
  ⟨[9, 6, 5, 1, 15, 14], [3, 8, 0, 9, 6, 8, 1, 6]⟩,
  ⟨[9, 6, 3, 10, 17, 14], [1, 8, 0, 8, 3, 8, 0, 8]⟩,
  ⟨[1, 6, 9, 5, 15, 12], [4, 8, 9, 4, 9, 4, 8, 4, 8, 4, 8, 4, 8]⟩,
  ⟨[6, 9, 3, 7, 15, 12], [1, 8, 0, 8, 6, 8, 0, 9]⟩,
  ⟨[4, 9, 6, 3, 17, 14], [2, 0, 8, 0, 3, 0, 8, 0, 3, 8, 2]⟩,
  ⟨[6, 9, 5, 7, 17, 12], [0, 8, 3, 8, 0, 8, 3, 0]⟩,
  ⟨[9, 6, 3, 1, 17, 14], [0, 8, 9, 1, 3, 8, 9, 3]⟩,
  ⟨[6, 9, 3, 10, 17, 12], [3, 9, 0, 8, 6, 9, 3]⟩,
  ⟨[9, 6, 3, 1, 15, 14], [0, 8, 3, 8, 9, 3, 8, 1, 8]⟩,
  ⟨[6, 9, 5, 1, 15, 12], [3, 0, 8, 3, 8, 0, 8, 3, 9]⟩,
  ⟨[1, 9, 6, 5, 17, 14], [4, 0, 8, 1, 3, 1, 8, 0, 6, 9, 2]⟩,
  ⟨[9, 6, 5, 7, 15, 14], [0, 9, 3, 9, 0, 9, 3, 0]⟩,
  ⟨[9, 6, 5, 1, 17, 14], [3, 8, 0, 9, 3, 9, 0, 8, 3]⟩,
  ⟨[4, 6, 9, 5, 15, 12], [5, 8, 0, 9, 1, 4, 9, 0, 9]⟩,
  ⟨[6, 9, 5, 10, 15, 12], [0, 3, 8, 0, 9, 6, 8, 1, 8]⟩,
  ⟨[9, 6, 3, 7, 17, 14], [0, 8, 0, 8, 3, 9, 1, 9]⟩,
  ⟨[9, 6, 3, 7, 15, 14], [3, 8, 1, 8, 3, 9, 3]⟩,
  ⟨[4, 6, 9, 3, 15, 12], [7, 0, 3, 8, 0, 8, 3, 0, 5, 8, 9, 3]⟩,
  ⟨[6, 9, 5, 7, 15, 12], [0, 8, 3, 8, 0, 8, 3, 9, 0]⟩,
  ⟨[1, 9, 6, 3, 17, 14], [4, 0, 1, 6, 8, 0, 9, 0, 5, 8, 0, 9]⟩,
  ⟨[6, 9, 3, 1, 15, 12], [0, 8, 9, 1, 3, 8, 9, 3, 8, 9]⟩,
  ⟨[9, 6, 5, 10, 15, 14], [0, 8, 3, 8, 0, 9, 6, 1]⟩,
  ⟨[6, 9, 5, 1, 17, 12], [3, 9, 0, 8, 6, 9, 1, 6]⟩,
  ⟨[4, 9, 6, 5, 17, 14], [4, 8, 0, 9, 1, 5, 9, 0, 8]⟩,
  ⟨[9, 6, 5, 10, 17, 14], [0, 8, 3, 8, 0, 9, 6, 9, 1]⟩,
  ⟨[1, 9, 6, 5, 15, 14], [7, 8, 7, 8, 7, 8, 7, 9, 7, 8, 9, 7]⟩,
  ⟨[6, 9, 3, 10, 15, 12], [0, 8, 0, 8, 6, 9, 1, 8]⟩,
  ⟨[6, 9, 3, 1, 17, 12], [0, 8, 3, 8, 9, 3, 8, 1, 9]⟩,
  ⟨[6, 9, 5, 10, 17, 12], [0, 9, 3, 9, 0, 8, 6, 1]⟩,
  ⟨[4, 9, 6, 3, 15, 14], [0, 1, 8, 7, 0, 3, 8, 0, 9, 6, 0, 2]⟩,
  ⟨[4, 6, 9, 3, 17, 12], [0, 1, 9, 7, 0, 3, 8, 0, 9, 6, 0, 2]⟩,
  ⟨[1, 6, 9, 5, 17, 12], [8, 4, 0, 8, 1, 3, 1, 8, 0, 6, 9, 2]⟩,
  ⟨[4, 9, 6, 5, 15, 14], [0, 8, 7, 0, 9, 1, 8, 2]⟩,
  ⟨[1, 6, 9, 3, 15, 12], [7, 9, 0, 8, 0, 6, 0, 1, 2, 8, 0, 8]⟩,
  ⟨[1, 6, 9, 3, 17, 12], [0, 9, 7, 0, 1, 3, 1, 8, 1, 9, 2]⟩,
  ⟨[4, 6, 9, 5, 17, 12], [0, 9, 7, 1, 9, 0, 8, 2]⟩,
  ⟨[1, 9, 6, 3, 15, 14], [0, 8, 7, 0, 1, 3, 0, 8, 0, 9, 2]⟩,
  ⟨[6, 9, 3, 16, 1, 15, 12], [0, 8, 9, 1, 6, 8, 6, 8, 9]⟩,
  ⟨[6, 9, 5, 1, 10, 15, 12], [0, 8, 0, 9, 6, 9, 0, 9]⟩,
  ⟨[9, 6, 3, 1, 7, 17, 14], [0, 3, 8, 0, 9, 3, 8, 1, 9]⟩,
  ⟨[9, 6, 5, 16, 1, 17, 14], [6, 0, 9, 3, 8, 1, 8, 3]⟩
]

def depthFiveMPDILEntry (j : Fin 52) : CosetEntryWord := depthFiveMPDILEntries[j.val]

def depthFiveMPDILRadius (j : Fin 52) : Nat := 20 - (depthFiveMPDILEntry j).moves.length

theorem depthFiveMPDILRadius_cases (j : Fin 52) :
    depthFiveMPDILRadius j = 15 ∨ depthFiveMPDILRadius j = 14 ∨ depthFiveMPDILRadius j = 13 ∨ depthFiveMPDILRadius j = 12 := by
  fin_cases j <;> decide +kernel

theorem depthFiveMPDILEntry_fit (j : Fin 52) :
    (depthFiveMPDILEntry j).moves.length + depthFiveMPDILRadius j ≤ 20 := by
  fin_cases j <;> decide +kernel

def depthFiveMPDILCornerImages : Vector (Vector (Fin 8) 8) 52 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 1, 7, 0, 2, 5, 3, 4],
  #v[0, 7, 1, 6, 4, 3, 5, 2],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 1, 0, 2, 3, 5, 4],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[0, 7, 4, 3, 1, 6, 5, 2],
  #v[0, 1, 2, 3, 7, 6, 5, 4],
  #v[3, 4, 7, 0, 2, 5, 6, 1],
  #v[5, 2, 4, 3, 1, 6, 0, 7],
  #v[3, 2, 7, 6, 4, 5, 0, 1],
  #v[4, 7, 6, 2, 5, 3, 0, 1],
  #v[6, 7, 2, 3, 1, 0, 5, 4],
  #v[0, 3, 7, 6, 4, 2, 1, 5],
  #v[0, 7, 2, 5, 1, 6, 3, 4],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[5, 2, 1, 6, 4, 3, 0, 7],
  #v[5, 2, 7, 0, 1, 6, 3, 4],
  #v[3, 2, 4, 5, 7, 6, 0, 1],
  #v[2, 1, 0, 4, 3, 5, 6, 7],
  #v[6, 1, 4, 3, 7, 0, 5, 2],
  #v[5, 4, 2, 3, 1, 0, 6, 7],
  #v[6, 0, 4, 5, 2, 1, 7, 3],
  #v[5, 4, 7, 6, 2, 3, 0, 1],
  #v[0, 1, 4, 5, 7, 6, 3, 2],
  #v[6, 1, 2, 5, 7, 0, 3, 4],
  #v[6, 5, 1, 0, 2, 4, 7, 3],
  #v[6, 7, 4, 5, 1, 0, 3, 2],
  #v[7, 1, 0, 4, 6, 5, 3, 2],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[3, 4, 1, 6, 2, 5, 0, 7],
  #v[3, 4, 2, 5, 7, 0, 6, 1],
  #v[0, 6, 2, 3, 4, 7, 1, 5],
  #v[3, 2, 1, 0, 4, 5, 6, 7],
  #v[4, 1, 6, 2, 3, 5, 0, 7],
  #v[5, 4, 1, 0, 2, 3, 6, 7],
  #v[3, 4, 1, 6, 7, 0, 5, 2],
  #v[5, 2, 7, 0, 4, 3, 6, 1],
  #v[6, 3, 7, 0, 2, 4, 1, 5],
  #v[0, 5, 1, 6, 4, 2, 7, 3],
  #v[2, 7, 0, 4, 5, 3, 6, 1],
  #v[6, 0, 4, 3, 2, 7, 1, 5],
  #v[1, 7, 6, 2, 0, 3, 5, 4],
  #v[1, 7, 0, 4, 6, 3, 5, 2],
  #v[0, 6, 2, 5, 4, 1, 7, 3],
  #v[7, 1, 6, 2, 0, 5, 3, 4],
  #v[0, 2, 1, 3, 4, 6, 5, 7],
  #v[3, 2, 7, 6, 4, 5, 0, 1],
  #v[6, 7, 4, 5, 1, 0, 3, 2],
  #v[6, 4, 1, 3, 2, 0, 5, 7]
]

def depthFiveMPDILCornerImage (j : Fin 52) : Vector (Fin 8) 8 := depthFiveMPDILCornerImages[j.val]

def depthFiveMPDILCanonicalWord : List (Fin 18) := [17, 14, 3, 9, 6]

def depthFiveMPDILCanonicalKey : ValidJobKey := validWordKey (depthFiveMPDILCanonicalWord.map turnAt)

theorem depthFiveMPDILCanonicalKey_mem : depthFiveMPDILCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMPDILCanonicalWord) (by decide +kernel)

theorem depthFiveMPDILCanonicalKey_rank : depthFiveMPDILCanonicalKey.rank.val = 1406593013 :=
  rank_of_checked_address (w := depthFiveMPDILCanonicalWord) (by decide +kernel)

theorem depthFiveMPDILCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveMPDILBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveMPDILCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveMPDILBase)
    (target := depthFiveMPDILCanonicalWord) (axis := 1) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
