module

public import Rubik.OddHTMKernelFiveTurnAPCQIMDMLM
public import Rubik.OddHTMKernelDepthFiveADMBKColumnChecked
public import Rubik.OddHTMKernelDepthFiveADMHKColumnChecked
public import Rubik.OddHTMKernelDepthSixADMPADColumnChecked

/-! Assemble the current twenty-turn certificates, including the first exact-six coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys

noncomputable def remainingFiveTurnCases : Finset ValidJobKey :=
  (((fiveTurnRosterKeys \ shallowRosterKeys) \ apcqiMDMLMKeys).erase depthFiveADMBKCanonicalKey).erase
    depthFiveADMHKCanonicalKey

noncomputable def remainingBeyondFiveTurnCases : Finset ValidJobKey :=
  keysBeyondFiveTurnRoster.erase depthSixADMPADKey

private theorem admbk_mem_uncovered : depthFiveADMBKCanonicalKey ∈
    (fiveTurnRosterKeys \ shallowRosterKeys) \ apcqiMDMLMKeys := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply fiveTurnColumnKeys_subset
    apply List.mem_toFinset.mpr
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro member
    have rank := List.mem_map_of_mem (f := fun key : ValidJobKey => key.rank.val) (List.mem_toFinset.mp member)
    simp only [apcqiMDMLMKeyList, depthFiveADMBKCanonicalKey_rank, List.map_cons, List.map_nil,
      depthFiveMDMLMCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank] at rank
    exact (by decide +kernel : 1409985050 ∉ [399912388, 14077889, 13448838, 5345307, 6720921, 4505442]) rank

private theorem admhk_mem_uncovered : depthFiveADMHKCanonicalKey ∈
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ apcqiMDMLMKeys).erase depthFiveADMBKCanonicalKey := by
  apply Finset.mem_erase.mpr
  constructor
  · intro equal
    have rank := congrArg (fun key : ValidJobKey => key.rank.val) equal
    exact (by decide +kernel : (1410210311 : Nat) ≠ 1409985050)
      (by simpa only [depthFiveADMHKCanonicalKey_rank, depthFiveADMBKCanonicalKey_rank] using rank)
  · apply Finset.mem_sdiff.mpr
    constructor
    · apply fiveTurnColumnKeys_subset
      apply List.mem_toFinset.mpr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro member
      have rank := List.mem_map_of_mem (f := fun key : ValidJobKey => key.rank.val) (List.mem_toFinset.mp member)
      simp only [apcqiMDMLMKeyList, depthFiveADMHKCanonicalKey_rank, List.map_cons, List.map_nil,
        depthFiveMDMLMCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank] at rank
      exact (by decide +kernel : 1410210311 ∉ [399912388, 14077889, 13448838, 5345307, 6720921, 4505442]) rank

theorem remainingFiveTurnCases_card : remainingFiveTurnCases.card = 2132 := by
  rw [remainingFiveTurnCases, Finset.card_erase_of_mem admhk_mem_uncovered, Finset.card_erase_of_mem admbk_mem_uncovered,
    fiveTurnCases_without_APCQI_MDMLM_card]

theorem remainingBeyondFiveTurnCases_card : remainingBeyondFiveTurnCases.card = 55879952 := by
  rw [remainingBeyondFiveTurnCases, Finset.card_erase_of_mem depthSixADMPADKey_mem, keysBeyondFiveTurnRoster_card]

theorem diameter_twenty_of_remaining_coset_cases
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondFiveTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_of_canonical_job_count canonicalJobs Finset.Subset.rfl (fun w member => ?_) le_rfl
  by_cases shallow : validWordKey w ∈ shallowRosterKeys
  · exact solvedBy_twenty_of_shallow_canonical_key w shallow
  by_cases short : validWordKey w ∈ fiveTurnRosterKeys
  · by_cases covered : validWordKey w ∈ apcqiMDMLMKeys
    · exact apcqiMDMLMKeys_solved w covered
    by_cases admbk : validWordKey w = depthFiveADMBKCanonicalKey
    · exact depthFiveADMBKCanonicalKey_twenty w admbk
    by_cases admhk : validWordKey w = depthFiveADMHKCanonicalKey
    · exact depthFiveADMHKCanonicalKey_twenty w admhk
    exact five w (Finset.mem_erase.mpr ⟨admhk, Finset.mem_erase.mpr
      ⟨admbk, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨short, shallow⟩, covered⟩⟩⟩)
  · by_cases admpad : validWordKey w = depthSixADMPADKey
    · exact depthSixADMPADKey_twenty w admpad
    exact deeper w (Finset.mem_erase.mpr ⟨admpad, Finset.mem_sdiff.mpr ⟨member, short⟩⟩)

end Rubik.Cube.Odd.HTM.KernelCover
