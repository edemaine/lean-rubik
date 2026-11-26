module

public import Rubik.OddHTMKernelMBKBMCases
public import Rubik.OddHTMKernelDepthFiveADPBQColumnChecked

/-! Add the verified ADPBQ cover to the twenty-turn case partition. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

noncomputable def remainingFiveTurnCasesAfterADPBQ : Finset ValidJobKey :=
  remainingFiveTurnCasesAfterMBKBM.erase depthFiveADPBQCanonicalKey

theorem depthFiveADPBQCanonicalKey_mem_remainingAfterMBKBM :
    depthFiveADPBQCanonicalKey ∈ remainingFiveTurnCasesAfterMBKBM :=
  Finset.mem_erase.mpr ⟨depthFiveADPBQCanonicalKey_ne_MBKBM, depthFiveADPBQCanonicalKey_mem_remainingAfterADMHQ⟩

theorem remainingFiveTurnCasesAfterADPBQ_card : remainingFiveTurnCasesAfterADPBQ.card = 2129 := by
  rw [remainingFiveTurnCasesAfterADPBQ,
    Finset.card_erase_of_mem depthFiveADPBQCanonicalKey_mem_remainingAfterMBKBM,
    remainingFiveTurnCasesAfterMBKBM_card]

theorem diameter_twenty_of_remaining_after_ADPBQ
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCasesAfterADPBQ → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_after_MBKBM (fun w member => ?_) six deeper
  by_cases proved : validWordKey w = depthFiveADPBQCanonicalKey
  · exact depthFiveADPBQCanonicalKey_twenty w proved
  · exact five w (Finset.mem_erase.mpr ⟨proved, member⟩)

end Rubik.Cube.Odd.HTM.KernelCover
