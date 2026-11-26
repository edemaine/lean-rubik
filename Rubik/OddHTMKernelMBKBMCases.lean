module

public import Rubik.OddHTMKernelADMHQCases
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnChecked

/-! Add the checked MBKBM cover to the remaining twenty-turn obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

private def certifiedFiveTurnRanks : List Nat :=
  1409897570 :: 1410210311 :: 1409985050 ::
  apcqiMDMLMKeyList.map (fun key => key.rank.val)

private theorem remainingAfterADMHQ_of_rank {key : ValidJobKey}
    (exactFive : key ∈ fiveTurnRosterKeys \ shallowRosterKeys)
    (newRank : key.rank.val ∉ certifiedFiveTurnRanks) :
    key ∈ remainingFiveTurnCasesAfterADMHQ := by
  have unequal (other : ValidJobKey) (rank : other.rank.val ∈ certifiedFiveTurnRanks) :
      key ≠ other := fun same => newRank (same ▸ rank)
  have outside : key ∉ apcqiMDMLMKeys := by
    intro member
    have rank := List.mem_map_of_mem (f := fun k : ValidJobKey => k.rank.val) (List.mem_toFinset.mp member)
    exact newRank (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rank)))
  have admhq : key ≠ depthFiveADMHQCanonicalKey := unequal _ (by
    rw [depthFiveADMHQCanonicalKey_rank]
    exact List.mem_cons_self)
  have admhk : key ≠ depthFiveADMHKCanonicalKey := unequal _ (by
    rw [depthFiveADMHKCanonicalKey_rank]
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  have admbk : key ≠ depthFiveADMBKCanonicalKey := unequal _ (by
    rw [depthFiveADMBKCanonicalKey_rank]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact Finset.mem_erase.mpr ⟨admhq, Finset.mem_erase.mpr ⟨admhk,
    Finset.mem_erase.mpr ⟨admbk, Finset.mem_sdiff.mpr ⟨exactFive, outside⟩⟩⟩⟩

theorem depthFiveMBKBMCanonicalKey_mem_remainingAfterADMHQ :
    depthFiveMBKBMCanonicalKey ∈ remainingFiveTurnCasesAfterADMHQ := by
  apply remainingAfterADMHQ_of_rank
  · apply Finset.mem_sdiff.mpr
    refine ⟨(mem_fiveTurnRosterKeys_iff _).mpr
      ⟨depthFiveMBKBMCanonicalKey_mem, depthFiveMBKBMCanonicalWord.map turnAt, by decide, rfl⟩, ?_⟩
    intro shallow
    have rank := rank_mem_shallowRosterRanks shallow
    rw [depthFiveMBKBMCanonicalKey_rank] at rank
    exact (by decide +kernel : 4478976 ∉ shallowRosterRanks) rank
  · simp only [depthFiveMBKBMCanonicalKey_rank, certifiedFiveTurnRanks, apcqiMDMLMKeyList,
      List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
    decide +kernel

theorem depthFiveADPBQCanonicalKey_mem_remainingAfterADMHQ :
    depthFiveADPBQCanonicalKey ∈ remainingFiveTurnCasesAfterADMHQ := by
  apply remainingAfterADMHQ_of_rank
  · apply fiveTurnColumnKeys_subset
    apply List.mem_toFinset.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · simp only [depthFiveADPBQCanonicalKey_rank, certifiedFiveTurnRanks, apcqiMDMLMKeyList,
      List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
    decide +kernel

theorem depthFiveADPBQCanonicalKey_ne_MBKBM : depthFiveADPBQCanonicalKey ≠ depthFiveMBKBMCanonicalKey := by
  intro same
  have rank := congrArg (fun key : ValidJobKey => key.rank.val) same
  rw [depthFiveADPBQCanonicalKey_rank, depthFiveMBKBMCanonicalKey_rank] at rank
  exact (by decide : (1409965367 : Nat) ≠ 4478976) rank

noncomputable def remainingFiveTurnCasesAfterMBKBM : Finset ValidJobKey :=
  remainingFiveTurnCasesAfterADMHQ.erase depthFiveMBKBMCanonicalKey

theorem remainingFiveTurnCasesAfterMBKBM_card : remainingFiveTurnCasesAfterMBKBM.card = 2130 := by
  rw [remainingFiveTurnCasesAfterMBKBM,
    Finset.card_erase_of_mem depthFiveMBKBMCanonicalKey_mem_remainingAfterADMHQ,
    remainingFiveTurnCasesAfterADMHQ_card]

theorem diameter_twenty_of_remaining_after_MBKBM
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCasesAfterMBKBM → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_after_ADMHQ (fun w member => ?_) six deeper
  by_cases proved : validWordKey w = depthFiveMBKBMCanonicalKey
  · exact depthFiveMBKBMCanonicalKey_twenty w proved
  · exact five w (Finset.mem_erase.mpr ⟨proved, member⟩)

end Rubik.Cube.Odd.HTM.KernelCover
