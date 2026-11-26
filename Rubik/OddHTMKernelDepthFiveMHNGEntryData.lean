module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetColumnRadii
public import Rubik.OddHTMKernelFiveTurnRosterWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs

def depthFiveMHNGBase (i : Fin 3) : List (Fin 18) :=
  (#v[[12, 7, 13, 6, 12], [12, 7, 13, 6, 13], [12, 7, 13, 6, 16]] : Vector (List (Fin 18)) 3)[i.val]

def depthFiveMHNGShift (j : Fin 46) : List (Fin 10) :=
  (#v[[], [3, 8, 9, 6], [0, 3, 8, 0, 8, 3, 0, 8], [0, 3, 8, 0, 9, 6, 1, 8], [0, 3, 8, 0, 8, 3, 0], [8], [0, 3, 8, 0, 9, 6, 1], [3, 8, 9, 6, 8], [3, 8, 6, 9, 6, 8], [3, 8, 0, 8, 3, 8, 0, 8], [0, 3, 8, 0, 2, 7, 8, 0, 2, 7, 8], [0, 3, 9, 1, 2, 7, 8, 1, 2, 7, 8], [0, 8, 0, 8, 0], [0, 8, 0, 9, 1, 9], [3, 8, 6, 9, 6], [0, 3, 9, 1, 2, 7, 8, 1, 2, 7], [3, 8, 6, 8, 3], [3, 8, 0, 9, 6, 9, 0], [0, 3, 8, 0, 2, 7, 8, 0, 2, 7], [3, 9, 0, 9, 3, 9, 0], [0, 8, 0, 8, 0, 9], [3, 8, 6, 8, 3, 8], [3, 8, 0, 9, 6, 9, 0, 9], [0, 8, 0, 9, 1], [0, 1, 3, 8, 0, 1, 7, 9, 6, 9], [0, 1, 3, 8, 0, 1, 5, 8, 3, 8, 9], [3, 8, 5, 8, 3], [0, 1, 3, 8, 0, 1, 7, 8, 3, 8, 9], [3, 8, 7, 9, 6, 8], [0, 1, 3, 8, 0, 1, 5, 9, 6, 8, 9], [3, 8, 5, 8, 3, 8], [0, 1, 3, 8, 0, 1, 7, 8, 3, 9], [0, 1, 3, 8, 0, 1, 5, 8, 3, 9], [0, 1, 3, 8, 0, 1, 5, 9, 6, 9], [3, 8, 7, 8, 3], [3, 8, 5, 9, 6], [3, 8, 5, 9, 6, 8], [0, 1, 3, 8, 0, 1, 7, 9, 6, 8, 9], [3, 8, 7, 9, 6], [3, 8, 7, 8, 3, 8], [4, 5, 8, 0, 5, 0, 2, 7, 8], [3, 0, 9, 4, 0, 3, 9, 3, 8, 9, 1], [3, 0, 2, 5, 0, 4, 8, 3, 8], [3, 1, 8, 3, 7, 0, 6, 1, 9, 6, 0], [3, 1, 9, 4, 0, 6, 8, 6, 8, 9, 1], [3, 0, 2, 5, 0, 4, 8, 3]] : Vector (List (Fin 10)) 46)[j.val]

def depthFiveMHNGRadius (j : Fin 46) : Nat :=
  (#v[15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13] : Vector Nat 46)[j.val]

def depthFiveMHNGEntryWords : Vector (Vector (List (Fin 18)) 46) 3 := #v[
  #v[[14, 8, 13, 7, 14], [14, 8, 16, 10, 14], [14, 6, 13, 7, 12], [14, 6, 16, 10, 12], [14, 6, 13, 7, 14], [14, 8, 13, 7, 12], [14, 6, 16, 10, 14], [14, 8, 16, 10, 12], [14, 10, 8, 16, 10, 12], [14, 8, 17, 12, 1, 15], [14, 10, 6, 13, 7, 12], [14, 10, 6, 16, 10, 12], [14, 6, 17, 12, 1, 15], [14, 6, 15, 14, 4, 17], [14, 10, 8, 16, 10, 14], [14, 10, 6, 16, 10, 14], [14, 10, 8, 13, 7, 14], [14, 8, 15, 14, 4, 17], [14, 10, 6, 13, 7, 14], [14, 8, 17, 12, 1, 17], [14, 6, 17, 12, 1, 17], [14, 10, 8, 13, 7, 12], [14, 8, 15, 14, 4, 15], [14, 6, 15, 14, 4, 15], [14, 9, 6, 16, 10, 14], [14, 11, 6, 13, 7, 12], [14, 11, 8, 13, 7, 14], [14, 9, 6, 13, 7, 12], [14, 9, 8, 16, 10, 12], [14, 11, 6, 16, 10, 12], [14, 11, 8, 13, 7, 12], [14, 9, 6, 13, 7, 14], [14, 11, 6, 13, 7, 14], [14, 11, 6, 16, 10, 14], [14, 9, 8, 13, 7, 14], [14, 11, 8, 16, 10, 14], [14, 11, 8, 16, 10, 12], [14, 9, 6, 16, 10, 12], [14, 9, 8, 16, 10, 14], [14, 9, 8, 13, 7, 12], [14, 1, 9, 6, 1, 10, 14], [14, 4, 9, 6, 4, 7, 14], [14, 1, 11, 8, 1, 7, 14], [14, 4, 9, 6, 4, 7, 12], [14, 4, 11, 8, 4, 10, 14], [14, 1, 11, 8, 1, 7, 12]],
  #v[[13, 8, 13, 7, 14], [13, 8, 16, 10, 14], [13, 6, 13, 7, 12], [13, 6, 16, 10, 12], [13, 6, 13, 7, 14], [13, 8, 13, 7, 12], [13, 6, 16, 10, 14], [13, 8, 16, 10, 12], [13, 10, 8, 16, 10, 12], [13, 8, 17, 12, 1, 15], [13, 10, 6, 13, 7, 12], [13, 10, 6, 16, 10, 12], [13, 6, 17, 12, 1, 15], [13, 6, 15, 14, 4, 17], [13, 10, 8, 16, 10, 14], [13, 10, 6, 16, 10, 14], [13, 10, 8, 13, 7, 14], [13, 8, 15, 14, 4, 17], [13, 10, 6, 13, 7, 14], [13, 8, 17, 12, 1, 17], [13, 6, 17, 12, 1, 17], [13, 10, 8, 13, 7, 12], [13, 8, 15, 14, 4, 15], [13, 6, 15, 14, 4, 15], [13, 9, 6, 16, 10, 14], [10, 4, 9, 8, 4, 12], [13, 11, 8, 13, 7, 14], [13, 9, 6, 13, 7, 12], [13, 9, 8, 16, 10, 12], [13, 11, 6, 16, 10, 12], [13, 11, 8, 13, 7, 12], [13, 9, 6, 13, 7, 14], [10, 4, 9, 8, 4, 14], [13, 11, 6, 16, 10, 14], [10, 1, 11, 6, 1, 14], [13, 11, 8, 16, 10, 14], [13, 11, 8, 16, 10, 12], [13, 9, 6, 16, 10, 12], [13, 9, 8, 16, 10, 14], [10, 1, 11, 6, 1, 12], [13, 1, 9, 6, 1, 10, 14], [13, 4, 9, 6, 4, 7, 14], [13, 1, 11, 8, 1, 7, 14], [13, 4, 9, 6, 4, 7, 12], [13, 4, 11, 8, 4, 10, 14], [13, 1, 11, 8, 1, 7, 12]],
  #v[[16, 8, 13, 7, 14], [16, 8, 16, 10, 14], [16, 6, 13, 7, 12], [16, 6, 16, 10, 12], [16, 6, 13, 7, 14], [16, 8, 13, 7, 12], [16, 6, 16, 10, 14], [16, 8, 16, 10, 12], [16, 10, 8, 16, 10, 12], [16, 8, 17, 12, 1, 15], [16, 10, 6, 13, 7, 12], [16, 10, 6, 16, 10, 12], [16, 6, 17, 12, 1, 15], [16, 6, 15, 14, 4, 17], [16, 10, 8, 16, 10, 14], [16, 10, 6, 16, 10, 14], [16, 10, 8, 13, 7, 14], [16, 8, 15, 14, 4, 17], [16, 10, 6, 13, 7, 14], [16, 8, 17, 12, 1, 17], [16, 6, 17, 12, 1, 17], [16, 10, 8, 13, 7, 12], [16, 8, 15, 14, 4, 15], [16, 6, 15, 14, 4, 15], [16, 9, 6, 16, 10, 14], [16, 11, 6, 13, 7, 12], [16, 11, 8, 13, 7, 14], [16, 9, 6, 13, 7, 12], [7, 1, 11, 6, 1, 12], [7, 4, 9, 8, 4, 12], [16, 11, 8, 13, 7, 12], [16, 9, 6, 13, 7, 14], [16, 11, 6, 13, 7, 14], [7, 4, 9, 8, 4, 14], [16, 9, 8, 13, 7, 14], [16, 11, 8, 16, 10, 14], [16, 11, 8, 16, 10, 12], [16, 9, 6, 16, 10, 12], [7, 1, 11, 6, 1, 14], [16, 9, 8, 13, 7, 12], [16, 1, 9, 6, 1, 10, 14], [16, 4, 9, 6, 4, 7, 14], [16, 1, 11, 8, 1, 7, 14], [16, 4, 9, 6, 4, 7, 12], [16, 4, 11, 8, 4, 10, 14], [16, 1, 11, 8, 1, 7, 12]]
]

def depthFiveMHNGEntry (i : Fin 3) (j : Fin 46) : CosetEntryWord :=
  ⟨depthFiveMHNGEntryWords[i.val][j.val], depthFiveMHNGShift j⟩

def depthFiveMHNGCornerImages : Vector (Vector (Fin 8) 8) 46 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[0, 7, 2, 5, 4, 3, 6, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 1, 4, 3, 2, 5, 0, 7],
  #v[4, 1, 0, 3, 6, 5, 2, 7],
  #v[4, 1, 0, 3, 6, 5, 2, 7],
  #v[4, 1, 0, 3, 6, 5, 2, 7],
  #v[2, 1, 6, 3, 0, 5, 4, 7],
  #v[4, 1, 0, 3, 6, 5, 2, 7],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[4, 7, 0, 5, 6, 3, 2, 1],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[4, 7, 0, 5, 6, 3, 2, 1],
  #v[2, 1, 6, 3, 0, 5, 4, 7],
  #v[2, 1, 6, 3, 0, 5, 4, 7],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[2, 1, 6, 3, 0, 5, 4, 7],
  #v[4, 7, 0, 5, 6, 3, 2, 1],
  #v[4, 7, 0, 5, 6, 3, 2, 1],
  #v[2, 7, 6, 5, 0, 3, 4, 1],
  #v[4, 1, 6, 5, 0, 3, 2, 7],
  #v[2, 7, 0, 3, 6, 5, 4, 1],
  #v[2, 7, 0, 3, 6, 5, 4, 1],
  #v[2, 1, 0, 5, 6, 3, 4, 7],
  #v[4, 1, 6, 5, 0, 3, 2, 7],
  #v[2, 1, 0, 5, 6, 3, 4, 7]
]

def depthFiveMHNGCornerImage (j : Fin 46) : Vector (Fin 8) 8 := depthFiveMHNGCornerImages[j.val]

structure DepthFiveMHNGCanonicalEntry where
  axis : Fin 16
  address : Nat
  word : List (Fin 18)

def depthFiveMHNGCanonicalEntry (i : Fin 3) : DepthFiveMHNGCanonicalEntry :=
  (#v[
    ⟨5, 111975768, [12, 10, 13, 11, 12]⟩,
    ⟨5, 111975030, [12, 10, 13, 11, 13]⟩,
    ⟨5, 111975863, [12, 10, 13, 11, 16]⟩
  ] : Vector DepthFiveMHNGCanonicalEntry 3)[i.val]

def depthFiveMHNGCanonicalKey (i : Fin 3) : ValidJobKey :=
  validWordKey ((depthFiveMHNGCanonicalEntry i).word.map turnAt)

private theorem depthFiveMHNGKey0_address :
    recordedJobAddress (recordedWordKey [12, 10, 13, 11, 12]) = 111975768 := by
  decide +kernel

private theorem depthFiveMHNGKey0_axial :
    jobIndex (recordedAxialKey 5 (recordedWordKey [12, 7, 13, 6, 12])) =
      jobIndex (recordedWordKey [12, 10, 13, 11, 12]) := by
  decide +kernel

private theorem depthFiveMHNGKey1_address :
    recordedJobAddress (recordedWordKey [12, 10, 13, 11, 13]) = 111975030 := by
  decide +kernel

private theorem depthFiveMHNGKey1_axial :
    jobIndex (recordedAxialKey 5 (recordedWordKey [12, 7, 13, 6, 13])) =
      jobIndex (recordedWordKey [12, 10, 13, 11, 13]) := by
  decide +kernel

private theorem depthFiveMHNGKey2_address :
    recordedJobAddress (recordedWordKey [12, 10, 13, 11, 16]) = 111975863 := by
  decide +kernel

private theorem depthFiveMHNGKey2_axial :
    jobIndex (recordedAxialKey 5 (recordedWordKey [12, 7, 13, 6, 16])) =
      jobIndex (recordedWordKey [12, 10, 13, 11, 16]) := by
  decide +kernel

theorem depthFiveMHNGCanonicalKey_rank (i : Fin 3) :
    (depthFiveMHNGCanonicalKey i).rank.val = (depthFiveMHNGCanonicalEntry i).address := by
  apply rank_of_checked_address (w := (depthFiveMHNGCanonicalEntry i).word)
  fin_cases i
  · exact depthFiveMHNGKey0_address
  · exact depthFiveMHNGKey1_address
  · exact depthFiveMHNGKey2_address

private theorem depthFiveMHNGCanonicalRosterRank (i : Fin 3) :
    (depthFiveMHNGCanonicalEntry i).address ∈ fiveTurnRosterRanks := by
  fin_cases i <;> decide +kernel

theorem depthFiveMHNGCanonicalKey_mem (i : Fin 3) : depthFiveMHNGCanonicalKey i ∈ canonicalJobs := by
  obtain ⟨w, _, isCanonical, rank⟩ := fiveTurnRosterRanks_word (depthFiveMHNGCanonicalRosterRank i)
  have key : validWordKey w = depthFiveMHNGCanonicalKey i :=
    ValidJobKey.rank_injective (Fin.ext (rank.trans (depthFiveMHNGCanonicalKey_rank i).symm))
  rw [← key, mem_canonicalJobs, validWordKey_unpack]
  exact isCanonical

private theorem depthFiveMHNGCanonicalKey_axial (i : Fin 3) :
    jobIndex (recordedAxialKey (depthFiveMHNGCanonicalEntry i).axis (recordedWordKey (depthFiveMHNGBase i))) =
      jobIndex (recordedWordKey (depthFiveMHNGCanonicalEntry i).word) := by
  fin_cases i
  · exact depthFiveMHNGKey0_axial
  · exact depthFiveMHNGKey1_axial
  · exact depthFiveMHNGKey2_axial

theorem depthFiveMHNGCanonicalKey_solved {i : Fin 3}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition (depthFiveMHNGBase i)) → SolvedBy 20 g)
    (w : List Turn) (same : validWordKey w = depthFiveMHNGCanonicalKey i) :
    SolvedBy 20 (eval action w) :=
  solve_of_axial_record (base := depthFiveMHNGBase i)
    (target := (depthFiveMHNGCanonicalEntry i).word) (depthFiveMHNGCanonicalKey_axial i) cover w same

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
