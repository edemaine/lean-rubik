module

public import Rubik.OddHTMKernelShallowChecked
public import Rubik.OddHTMKernelFiveTurnColumnKeys
public import Rubik.OddHTMKernelDepthFiveMDMLMChecked
public import Rubik.OddHTMKernelDepthFiveAPCQICoverChecked
import Mathlib.Tactic

/-! The verified APCQI and MDMLM cases extend the shallow twenty-turn cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs keysBeyondShallow fiveTurnRosterKeys shallowRosterKeys

def apcqiMDMLMKeyList : List ValidJobKey :=
  [depthFiveMDMLMCanonicalKey, depthFiveAPCQICanonicalKey 0, depthFiveAPCQICanonicalKey 1,
    depthFiveAPCQICanonicalKey 2, depthFiveAPCQICanonicalKey 3, depthFiveAPCQICanonicalKey 4]

def apcqiMDMLMKeys : Finset ValidJobKey := apcqiMDMLMKeyList.toFinset

theorem apcqiMDMLMKeys_card : apcqiMDMLMKeys.card = 6 := by
  have distinct : apcqiMDMLMKeyList.Nodup := by
    apply List.Nodup.of_map (fun k : ValidJobKey => k.rank.val)
    simp only [apcqiMDMLMKeyList, List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank,
      depthFiveAPCQICanonicalKey_rank]
    decide +kernel
  rw [apcqiMDMLMKeys, List.toFinset_card_of_nodup distinct]
  rfl

theorem apcqiMDMLMKeys_subset : apcqiMDMLMKeys ⊆ fiveTurnRosterKeys \ shallowRosterKeys := by
  intro key member
  have sublist : List.Sublist apcqiMDMLMKeyList fiveTurnColumnKeyList := by
    unfold apcqiMDMLMKeyList fiveTurnColumnKeyList
    exact .cons₂ _ (.cons _ (.cons _ (.cons _ (.cons _ (.refl _)))))
  exact fiveTurnColumnKeys_subset (List.mem_toFinset.mpr (sublist.subset (List.mem_toFinset.mp member)))

theorem apcqiMDMLMKeys_solved (w : List Turn) (member : validWordKey w ∈ apcqiMDMLMKeys) :
    SolvedBy 20 (eval action w) := by
  simp only [apcqiMDMLMKeys, apcqiMDMLMKeyList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    at member
  rcases member with same | same | same | same | same | same
  · exact depthFiveMDMLMCanonicalKey_twenty w same
  · exact depthFiveAPCQICanonicalKey_twenty 0 w same
  · exact depthFiveAPCQICanonicalKey_twenty 1 w same
  · exact depthFiveAPCQICanonicalKey_twenty 2 w same
  · exact depthFiveAPCQICanonicalKey_twenty 3 w same
  · exact depthFiveAPCQICanonicalKey_twenty 4 w same

theorem fiveTurnCases_without_APCQI_MDMLM_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ apcqiMDMLMKeys).card = 2134 :=
  card_sdiff_from_counts _ _ apcqiMDMLMKeys_subset fiveTurnFreshKeys_card apcqiMDMLMKeys_card

theorem diameter_twenty_of_five_turn_cases_without_APCQI_MDMLM_and_deeper
    (five : ∀ w : List Turn, validWordKey w ∈ (fiveTurnRosterKeys \ shallowRosterKeys) \ apcqiMDMLMKeys →
      SolvedBy 20 (eval action w))
    (deep : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 5 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  refine diameter_twenty_of_five_turn_cases_and_deeper (fun w member => ?_) deep
  by_cases checked : validWordKey w ∈ apcqiMDMLMKeys
  · exact apcqiMDMLMKeys_solved w checked
  · exact five w (Finset.mem_sdiff.mpr ⟨member, checked⟩)

end Rubik.Cube.Odd.HTM.KernelCover
