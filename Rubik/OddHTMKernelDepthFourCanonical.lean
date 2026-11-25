module

public import Rubik.OddHTMKernelDepthFourData
public import Rubik.OddHTMKernelDepthFourADMA
public import Rubik.OddHTMKernelCanonicalCheck
public import Rubik.OddHTMKernelPhaseJobRecords
public import Rubik.OddHTMKernelAxialSolves
import Mathlib.Tactic

/-! Locate the two depth-four cosets in the selected canonical census. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def depthFourCanonicalWord : List (Fin 18) := [12, 15, 6, 9]

def depthFourADMACanonicalWord : List (Fin 18) := [12, 15, 5, 12]

private theorem canonical_of_record {w : List (Fin 18)}
    (ok : checkCanonical (recordedWordKey w) = true) :
    validWordKey (w.map turnAt) ∈ canonicalJobs := by
  rw [mem_canonicalJobs, validWordKey_unpack]
  apply (checkCanonical_word _).mp
  rwa [← recordedWordKey_eq]

theorem depthFourCanonicalWord_mem : validWordKey (depthFourCanonicalWord.map turnAt) ∈ canonicalJobs :=
  canonical_of_record (w := depthFourCanonicalWord) (by decide +kernel)

theorem depthFourADMACanonicalWord_mem : validWordKey (depthFourADMACanonicalWord.map turnAt) ∈ canonicalJobs :=
  canonical_of_record (w := depthFourADMACanonicalWord) (by decide +kernel)

private theorem rank_of_checked_address {w : List (Fin 18)} {address : Nat}
    (ok : recordedJobAddress (recordedWordKey w) = address) :
    (validWordKey (w.map turnAt)).rank.val = address := by
  rw [ValidJobKey.rank_val, ← recordedJobAddress_eq, validWordKey_unpack, ← recordedWordKey_eq]
  exact ok

theorem depthFourCanonicalWord_rank : (validWordKey (depthFourCanonicalWord.map turnAt)).rank.val = 1406400557 :=
  rank_of_checked_address (by decide +kernel)

theorem depthFourADMACanonicalWord_rank :
    (validWordKey (depthFourADMACanonicalWord.map turnAt)).rank.val = 354998626 :=
  rank_of_checked_address (by decide +kernel)

private theorem solve_of_axial_record {base target : List (Fin 18)} {budget : Nat} {axis : Fin 16}
    (key : jobIndex (recordedAxialKey axis (recordedWordKey base)) = jobIndex (recordedWordKey target))
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (base.map turnAt)) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = validWordKey (target.map turnAt)) :
    SolvedBy budget (eval action w) := by
  have same : jobKey w = jobKey (target.map turnAt) := by
    simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack eq
  have rel := jobIndex_injective key
  rw [recordedWordKey_eq, recordedAxialKey_eq, recordedWordKey_eq, ← same] at rel
  exact solvedBy_of_axialJobKey (axialSlot axis).property rel cover

/-- The complete row cover of the first depth-four coset supplies its canonical job. -/
theorem depthFourCanonicalWord_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = validWordKey (depthFourCanonicalWord.map turnAt)) :
    SolvedBy budget (eval action w) :=
  solve_of_axial_record (axis := 2) (by decide +kernel) cover w eq

/-- The complete row cover of the second depth-four coset supplies its canonical job. -/
theorem depthFourADMACanonicalWord_solved {budget : Nat}
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourADMA) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = validWordKey (depthFourADMACanonicalWord.map turnAt)) :
    SolvedBy budget (eval action w) :=
  solve_of_axial_record (axis := 2) (by decide +kernel) cover w eq

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
