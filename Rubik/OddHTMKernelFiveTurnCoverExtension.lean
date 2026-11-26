module

public import Rubik.OddHTMKernelADPBQCases

/-! A finite family of checked cosets can be added to the exact-five cover at once. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

theorem mem_remainingFiveTurnCasesAfterADPBQ_iff (key : ValidJobKey) :
    key ∈ remainingFiveTurnCasesAfterADPBQ ↔
      key ∈ fiveTurnRosterKeys ∧ key ∉ shallowRosterKeys ∧
      key ∉ fiveTurnColumnKeys ∧ key ≠ depthFiveMBKBMCanonicalKey := by
  simp only [remainingFiveTurnCasesAfterADPBQ, remainingFiveTurnCasesAfterMBKBM,
    remainingFiveTurnCasesAfterADMHQ, remainingFiveTurnCases, Finset.mem_erase, Finset.mem_sdiff,
    fiveTurnColumnKeys, fiveTurnColumnKeyList, apcqiMDMLMKeys, apcqiMDMLMKeyList,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor
  · rintro ⟨adpbq, mbkbm, admhq, admhk, admbk, ⟨roster, shallow⟩, mdmlm, apcqi⟩
    exact ⟨roster, shallow, ⟨mdmlm, admbk, admhk, admhq, adpbq, apcqi⟩, mbkbm⟩
  · rintro ⟨roster, shallow, ⟨mdmlm, admbk, admhk, admhq, adpbq, apcqi⟩, mbkbm⟩
    exact ⟨adpbq, mbkbm, admhq, admhk, admbk, ⟨roster, shallow⟩, mdmlm, apcqi⟩

theorem diameter_twenty_of_remaining_after_five_turn_family (covered : Finset ValidJobKey)
    (checked : ∀ w : List Turn, validWordKey w ∈ covered → SolvedBy 20 (eval action w))
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCasesAfterADPBQ \ covered → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_after_ADPBQ (fun w member => ?_) six deeper
  by_cases proved : validWordKey w ∈ covered
  · exact checked w proved
  · exact five w (Finset.mem_sdiff.mpr ⟨member, proved⟩)

end Rubik.Cube.Odd.HTM.KernelCover
