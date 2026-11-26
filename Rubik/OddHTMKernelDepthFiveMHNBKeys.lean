module

public import Rubik.OddHTMKernelDepthFiveMHNBFamilyRepairs
public import Rubik.OddHTMKernelDepthFourCanonical

/-! The two selected canonical keys covered by the MHNB family. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def depthFiveMHNBICanonicalWord : List (Fin 18) := [12, 10, 13, 4, 9]

def depthFiveMHNBICanonicalKey : ValidJobKey := validWordKey (depthFiveMHNBICanonicalWord.map turnAt)

theorem depthFiveMHNBICanonicalKey_mem : depthFiveMHNBICanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMHNBICanonicalWord) (by decide +kernel)

theorem depthFiveMHNBICanonicalKey_rank : depthFiveMHNBICanonicalKey.rank.val = 120932938 :=
  rank_of_checked_address (w := depthFiveMHNBICanonicalWord) (by decide +kernel)

theorem depthFiveMHNBICanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (mhnbFamilyPosition 0) → SolvedBy budget g)
    (word : List Turn) (same : validWordKey word = depthFiveMHNBICanonicalKey) :
    SolvedBy budget (eval action word) :=
  solve_of_axial_record (base := mhnbFamilyBase 0) (target := depthFiveMHNBICanonicalWord) (axis := 5)
    (by decide +kernel) cover word same

def depthFiveMHNBGCanonicalWord : List (Fin 18) := [17, 10, 16, 1, 11]

def depthFiveMHNBGCanonicalKey : ValidJobKey := validWordKey (depthFiveMHNBGCanonicalWord.map turnAt)

theorem depthFiveMHNBGCanonicalKey_mem : depthFiveMHNBGCanonicalKey ∈ canonicalJobs :=
  canonical_of_record (w := depthFiveMHNBGCanonicalWord) (by decide +kernel)

theorem depthFiveMHNBGCanonicalKey_rank : depthFiveMHNBGCanonicalKey.rank.val = 120932952 :=
  rank_of_checked_address (w := depthFiveMHNBGCanonicalWord) (by decide +kernel)

theorem depthFiveMHNBGCanonicalKey_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (mhnbFamilyPosition 1) → SolvedBy budget g)
    (word : List Turn) (same : validWordKey word = depthFiveMHNBGCanonicalKey) :
    SolvedBy budget (eval action word) :=
  solve_of_axial_record (base := mhnbFamilyBase 1) (target := depthFiveMHNBGCanonicalWord) (axis := 1)
    (by decide +kernel) cover word same

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
