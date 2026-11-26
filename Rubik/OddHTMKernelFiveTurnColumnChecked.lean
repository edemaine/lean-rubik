module

public import Rubik.OddHTMKernelShallowChecked
public import Rubik.OddHTMKernelFiveTurnColumnKeys
public import Rubik.OddHTMKernelDepthFiveMDMLMChecked
public import Rubik.OddHTMKernelDepthFiveAPCQICoverChecked
public import Rubik.OddHTMKernelDepthFiveADMBKColumnChecked
public import Rubik.OddHTMKernelDepthFiveADMHKColumnChecked
public import Rubik.OddHTMKernelDepthFiveADMHQColumnChecked
public import Rubik.OddHTMKernelDepthFiveADPBQColumnChecked

/-! Add the ten five-turn column covers to the checked shallow cases. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs keysBeyondShallow fiveTurnRosterKeys shallowRosterKeys

theorem fiveTurnColumnKeys_solved (w : List Turn) (member : validWordKey w ∈ fiveTurnColumnKeys) :
    SolvedBy 20 (eval action w) := by
  simp only [fiveTurnColumnKeys, fiveTurnColumnKeyList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same
  · exact depthFiveMDMLMCanonicalKey_twenty w same
  · exact depthFiveADMBKCanonicalKey_twenty w same
  · exact depthFiveADMHKCanonicalKey_twenty w same
  · exact depthFiveADMHQCanonicalKey_twenty w same
  · exact depthFiveADPBQCanonicalKey_twenty w same
  · exact depthFiveAPCQICanonicalKey_twenty 0 w same
  · exact depthFiveAPCQICanonicalKey_twenty 1 w same
  · exact depthFiveAPCQICanonicalKey_twenty 2 w same
  · exact depthFiveAPCQICanonicalKey_twenty 3 w same
  · exact depthFiveAPCQICanonicalKey_twenty 4 w same

theorem keysBeyondShallow_without_columnKeys_card :
    (keysBeyondShallow \ fiveTurnColumnKeys).card = 55882083 := by
  have subset : fiveTurnColumnKeys ⊆ keysBeyondShallow := by
    rw [keysBeyondShallow_partition]
    exact fun _ member => Finset.mem_union.mpr (Or.inl (fiveTurnColumnKeys_subset member))
  exact card_sdiff_from_counts _ _ subset keysBeyondShallow_card fiveTurnColumnKeys_card

theorem diameter_twenty_of_remaining_five_turn_cases_and_deeper
    (five : ∀ w : List Turn, validWordKey w ∈ (fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeys →
      SolvedBy 20 (eval action w))
    (deep : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 5 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_five_turn_cases_and_deeper (fun w member => ?_) deep
  by_cases checked : validWordKey w ∈ fiveTurnColumnKeys
  · exact fiveTurnColumnKeys_solved w checked
  · exact five w (Finset.mem_sdiff.mpr ⟨member, checked⟩)

end Rubik.Cube.Odd.HTM.KernelCover
