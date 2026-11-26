module

public import Rubik.OddHTMKernelSixTurnCasePartition
public import Rubik.OddHTMKernelDepthFiveADMHQColumnChecked

/-! Include the completed ADMHQ cover in the remaining twenty-turn obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

noncomputable def remainingFiveTurnCasesAfterADMHQ : Finset ValidJobKey :=
  remainingFiveTurnCases.erase depthFiveADMHQCanonicalKey

theorem depthFiveADMHQCanonicalKey_mem_remaining : depthFiveADMHQCanonicalKey ∈ remainingFiveTurnCases := by
  have included : depthFiveADMHQCanonicalKey ∈ fiveTurnColumnKeys := by
    apply List.mem_toFinset.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have outside : depthFiveADMHQCanonicalKey ∉ apcqiMDMLMKeys := by
    intro member
    have ranks := List.mem_map_of_mem (f := fun key : ValidJobKey => key.rank.val) (List.mem_toFinset.mp member)
    simp only [apcqiMDMLMKeyList, depthFiveADMHQCanonicalKey_rank, List.map_cons, List.map_nil,
      depthFiveMDMLMCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank] at ranks
    exact (by decide +kernel : 1409897570 ∉ [399912388, 14077889, 13448838, 5345307, 6720921, 4505442]) ranks
  have otherADMBK : depthFiveADMHQCanonicalKey ≠ depthFiveADMBKCanonicalKey := by
    intro same
    have ranks := congrArg (fun key : ValidJobKey => key.rank.val) same
    exact (by decide +kernel : (1409897570 : Nat) ≠ 1409985050)
      (by simpa only [depthFiveADMHQCanonicalKey_rank, depthFiveADMBKCanonicalKey_rank] using ranks)
  have otherADMHK : depthFiveADMHQCanonicalKey ≠ depthFiveADMHKCanonicalKey := by
    intro same
    have ranks := congrArg (fun key : ValidJobKey => key.rank.val) same
    exact (by decide +kernel : (1409897570 : Nat) ≠ 1410210311)
      (by simpa only [depthFiveADMHQCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank] using ranks)
  exact Finset.mem_erase.mpr ⟨otherADMHK, Finset.mem_erase.mpr
    ⟨otherADMBK, Finset.mem_sdiff.mpr ⟨fiveTurnColumnKeys_subset included, outside⟩⟩⟩

theorem remainingFiveTurnCasesAfterADMHQ_card : remainingFiveTurnCasesAfterADMHQ.card = 2131 := by
  rw [remainingFiveTurnCasesAfterADMHQ, Finset.card_erase_of_mem depthFiveADMHQCanonicalKey_mem_remaining,
    remainingFiveTurnCases_card]

theorem diameter_twenty_of_remaining_after_ADMHQ
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCasesAfterADMHQ → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_with_exact_six (fun w member => ?_) six deeper
  by_cases proved : validWordKey w = depthFiveADMHQCanonicalKey
  · exact depthFiveADMHQCanonicalKey_twenty w proved
  · exact five w (Finset.mem_erase.mpr ⟨proved, member⟩)

end Rubik.Cube.Odd.HTM.KernelCover
