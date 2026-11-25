module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetRecordedColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveADMBKBase : List (Fin 18) := [0, 3, 12, 1, 10]

def depthFiveADMBKEntries : Vector CosetEntryWord 30 := #v[
  ⟨[10, 1, 14, 5, 2], []⟩,
  ⟨[7, 4, 17, 2, 5], [0, 1, 4, 8, 9, 4, 5, 0, 1, 7]⟩,
  ⟨[1, 10, 14, 5, 2], [2, 8, 0, 8, 0, 4]⟩,
  ⟨[4, 7, 17, 2, 5], [0, 1, 4, 8, 0, 8, 1, 6, 0, 1, 2]⟩,
  ⟨[10, 1, 12, 5, 2], [0, 3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[7, 4, 15, 2, 5], [0, 4, 5, 0, 9, 0, 4, 5, 0, 8]⟩,
  ⟨[1, 10, 12, 5, 2], [0, 8, 0, 2, 8, 3, 0, 8, 0, 3, 8, 4]⟩,
  ⟨[4, 7, 15, 2, 5], [0, 9, 1, 4, 8, 3, 1, 9, 1, 3, 8, 4]⟩,
  ⟨[10, 1, 14, 3, 2], [1]⟩,
  ⟨[7, 4, 17, 0, 5], [1, 4, 8, 9, 4, 5, 0, 1, 7]⟩,
  ⟨[1, 10, 14, 3, 2], [1, 2, 8, 0, 8, 0, 4]⟩,
  ⟨[4, 7, 17, 0, 5], [1, 4, 8, 0, 8, 1, 6, 0, 1, 2]⟩,
  ⟨[10, 1, 12, 3, 2], [3, 1, 8, 1, 3, 1, 8, 3]⟩,
  ⟨[7, 4, 15, 0, 5], [4, 5, 0, 9, 0, 4, 5, 0, 8]⟩,
  ⟨[1, 10, 12, 3, 2], [0, 1, 8, 0, 2, 8, 3, 0, 8, 0, 3, 8, 4]⟩,
  ⟨[4, 7, 15, 0, 5], [9, 1, 4, 8, 3, 1, 9, 1, 3, 8, 4]⟩,
  ⟨[10, 1, 14, 5, 0], [0]⟩,
  ⟨[7, 4, 17, 2, 3], [0, 4, 8, 9, 4, 5, 0, 1, 7]⟩,
  ⟨[1, 10, 14, 5, 0], [0, 2, 8, 0, 8, 0, 4]⟩,
  ⟨[4, 7, 17, 2, 3], [0, 4, 8, 0, 8, 1, 6, 0, 1, 2]⟩,
  ⟨[10, 1, 12, 5, 0], [3, 0, 8, 0, 3, 0, 8, 3]⟩,
  ⟨[7, 4, 15, 2, 3], [4, 5, 0, 8, 0, 4, 5, 1, 8]⟩,
  ⟨[1, 10, 12, 5, 0], [8, 0, 2, 8, 3, 0, 8, 0, 3, 8, 4]⟩,
  ⟨[4, 7, 15, 2, 3], [0, 1, 9, 1, 4, 8, 3, 1, 9, 1, 3, 8, 4]⟩,
  ⟨[10, 1, 14, 3, 0], [0, 1]⟩,
  ⟨[7, 4, 17, 0, 3], [4, 8, 9, 4, 5, 0, 1, 7]⟩,
  ⟨[1, 10, 14, 3, 0], [0, 1, 2, 8, 0, 8, 0, 4]⟩,
  ⟨[4, 7, 17, 0, 3], [4, 8, 0, 8, 1, 6, 0, 1, 2]⟩,
  ⟨[1, 10, 12, 3, 0], [1, 8, 0, 2, 8, 3, 0, 8, 0, 3, 8, 4]⟩,
  ⟨[4, 7, 15, 0, 3], [1, 9, 1, 4, 8, 3, 1, 9, 1, 3, 8, 4]⟩
]

def depthFiveADMBKEntry (j : Fin 30) : CosetEntryWord := depthFiveADMBKEntries[j.val]

theorem depthFiveADMBKEntry_length (j : Fin 30) : (depthFiveADMBKEntry j).moves.length = 5 := by
  fin_cases j <;> rfl

def depthFiveADMBKCornerImages : Vector (Vector (Fin 8) 8) 30 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 1, 0, 2, 3, 5, 4],
  #v[0, 4, 7, 1, 3, 2, 6, 5],
  #v[3, 7, 1, 2, 5, 4, 0, 6],
  #v[0, 1, 7, 6, 4, 5, 3, 2],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 4, 2, 1, 6, 7, 3, 5],
  #v[3, 7, 4, 2, 0, 1, 5, 6],
  #v[3, 2, 1, 0, 4, 5, 6, 7],
  #v[5, 4, 1, 0, 2, 3, 6, 7],
  #v[3, 4, 7, 2, 0, 1, 6, 5],
  #v[3, 4, 1, 2, 6, 7, 0, 5],
  #v[3, 2, 7, 6, 4, 5, 0, 1],
  #v[5, 4, 7, 6, 2, 3, 0, 1],
  #v[3, 4, 1, 2, 6, 7, 0, 5],
  #v[3, 4, 7, 2, 0, 1, 6, 5],
  #v[0, 1, 2, 3, 7, 6, 5, 4],
  #v[6, 7, 2, 3, 1, 0, 5, 4],
  #v[0, 7, 4, 1, 3, 2, 5, 6],
  #v[0, 7, 2, 1, 5, 4, 3, 6],
  #v[0, 1, 4, 5, 7, 6, 3, 2],
  #v[6, 7, 4, 5, 1, 0, 3, 2],
  #v[0, 7, 2, 1, 5, 4, 3, 6],
  #v[0, 7, 4, 1, 3, 2, 5, 6],
  #v[3, 2, 1, 0, 7, 6, 5, 4],
  #v[5, 4, 2, 3, 1, 0, 6, 7],
  #v[3, 7, 4, 2, 0, 1, 5, 6],
  #v[0, 4, 2, 1, 6, 7, 3, 5],
  #v[3, 7, 1, 2, 5, 4, 0, 6],
  #v[0, 4, 7, 1, 3, 2, 6, 5]
]

def depthFiveADMBKCornerImage (j : Fin 30) : Vector (Fin 8) 8 := depthFiveADMBKCornerImages[j.val]

def depthFiveADMBKCanonicalWord : List (Fin 18) := [5, 2, 12, 4, 7]

def depthFiveADMBKCanonicalKey : ValidJobKey := validWordKey (depthFiveADMBKCanonicalWord.map turnAt)

theorem depthFiveADMBKCanonicalKey_mem : depthFiveADMBKCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveADMBKCanonicalWord) (by decide +kernel)

theorem depthFiveADMBKCanonicalKey_rank : depthFiveADMBKCanonicalKey.rank.val = 1409985050 :=
  rank_of_checked_address (w := depthFiveADMBKCanonicalWord) (by decide +kernel)

theorem depthFiveADMBKCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFiveADMBKBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFiveADMBKCanonicalKey) : SolvedBy budget (eval action w) :=
  solve_of_axial_record (base := depthFiveADMBKBase)
    (target := depthFiveADMBKCanonicalWord) (axis := 5) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
