module

public import Rubik.OddHTMKernelFiveTurnColumnChecked
public import Rubik.OddHTMKernelFiveTurnMPDILKey
public import Rubik.OddHTMKernelDepthFiveMPDILColumnChecked

/-! Add the checked MPDIL coset to the diameter reduction. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed

attribute [local irreducible] canonicalJobs keysBeyondShallow fiveTurnRosterKeys shallowRosterKeys

theorem fiveTurnColumnKeysWithMPDIL_solved (w : List Turn)
    (member : validWordKey w ∈ fiveTurnColumnKeysWithMPDIL) : SolvedBy 20 (eval action w) := by
  rcases Finset.mem_insert.mp member with mpdil | other
  · exact depthFiveMPDILCanonicalKey_twenty w mpdil
  · exact fiveTurnColumnKeys_solved w other

theorem keysBeyondShallow_without_columnKeysWithMPDIL_card :
    (keysBeyondShallow \ fiveTurnColumnKeysWithMPDIL).card = 55882082 := by
  have subset : fiveTurnColumnKeysWithMPDIL ⊆ keysBeyondShallow := by
    rw [keysBeyondShallow_partition]
    exact fun _ member => Finset.mem_union.mpr (Or.inl (fiveTurnColumnKeysWithMPDIL_subset member))
  exact card_sdiff_from_counts _ _ subset keysBeyondShallow_card fiveTurnColumnKeysWithMPDIL_card

theorem diameter_twenty_after_MPDIL
    (five : ∀ w : List Turn,
      validWordKey w ∈ (fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeysWithMPDIL →
      SolvedBy 20 (eval action w))
    (deep : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 5 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_five_turn_cases_and_deeper (fun w member => ?_) deep
  have earlier := Finset.mem_sdiff.mp member
  by_cases mpdil : validWordKey w = depthFiveMPDILCanonicalKey
  · exact depthFiveMPDILCanonicalKey_twenty w mpdil
  · exact five w (Finset.mem_sdiff.mpr ⟨earlier.1,
      fun included => (Finset.mem_insert.mp included).elim mpdil earlier.2⟩)

end Rubik.Cube.Odd.HTM.KernelCover
