module

public import Rubik.OddHTMKernelFiveTurnCoverExtension
public import Rubik.OddHTMKernelFiveTurnMPDILKey
public import Rubik.OddHTMKernelDepthFiveMPDILColumnChecked

/-! Add the checked MPDIL coset to the exact-five case cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

theorem depthFiveMPDILCanonicalKey_mem_remaining :
    depthFiveMPDILCanonicalKey ∈ remainingFiveTurnCasesAfterADPBQ := by
  rcases Finset.mem_sdiff.mp depthFiveMPDIL_exact_key with ⟨roster, noShallow⟩
  refine (mem_remainingFiveTurnCasesAfterADPBQ_iff _).mpr
    ⟨roster, noShallow, depthFiveMPDIL_not_mem_fiveTurnColumnKeys, ?_⟩
  intro equal
  have ranks := congrArg (fun key : ValidJobKey => key.rank.val) equal
  rw [depthFiveMPDILCanonicalKey_rank, depthFiveMBKBMCanonicalKey_rank] at ranks
  exact (by decide : (1406593013 : Nat) ≠ 4478976) ranks

noncomputable def remainingFiveTurnCasesAfterMPDIL : Finset ValidJobKey :=
  remainingFiveTurnCasesAfterADPBQ.erase depthFiveMPDILCanonicalKey

theorem remainingFiveTurnCasesAfterMPDIL_card : remainingFiveTurnCasesAfterMPDIL.card = 2128 := by
  rw [remainingFiveTurnCasesAfterMPDIL, Finset.card_erase_of_mem depthFiveMPDILCanonicalKey_mem_remaining,
    remainingFiveTurnCasesAfterADPBQ_card]

theorem diameter_twenty_of_remaining_after_MPDIL
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCasesAfterMPDIL → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_after_ADPBQ (fun w member => ?_) six deeper
  by_cases covered : validWordKey w = depthFiveMPDILCanonicalKey
  · exact depthFiveMPDILCanonicalKey_twenty w covered
  · exact five w (Finset.mem_erase.mpr ⟨covered, member⟩)

end Rubik.Cube.Odd.HTM.KernelCover
