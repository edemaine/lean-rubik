module

public import Rubik.OddHTMKernelSixTurnRoster
public import Rubik.OddHTMKernelVerifiedCosetCases

/-! Separate the exact-six cases from the deeper obligations in the twenty-turn cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys sixTurnRosterKeys

noncomputable def remainingExactSixTurnCases : Finset ValidJobKey :=
  (sixTurnRosterKeys \ fiveTurnRosterKeys).erase depthSixADMPADKey

noncomputable def remainingBeyondSixTurnCases : Finset ValidJobKey :=
  canonicalJobs \ sixTurnRosterKeys

theorem remainingExactSixTurnCases_card_of_roster
    (roster : ∀ k, k ∈ sixTurnRosterKeys ↔ k ∈ canonicalJobs ∧
      ∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = k)
    (count : (sixTurnRosterKeys \ fiveTurnRosterKeys).card = 26024) :
    remainingExactSixTurnCases.card = 26023 := by
  obtain ⟨canonical, deeper⟩ := Finset.mem_sdiff.mp depthSixADMPADKey_mem
  have six : depthSixADMPADKey ∈ sixTurnRosterKeys :=
    (roster _).mpr ⟨canonical, depthSixADMPADBase.map turnAt, by decide, rfl⟩
  rw [remainingExactSixTurnCases, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨six, deeper⟩), count]

theorem remainingBeyondSixTurnCases_card_of_roster
    (roster : ∀ k, k ∈ sixTurnRosterKeys ↔ k ∈ canonicalJobs ∧
      ∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = k)
    (count : sixTurnRosterKeys.card = 28367) :
    remainingBeyondSixTurnCases.card = 55853929 := by
  have subset : sixTurnRosterKeys ⊆ canonicalJobs := fun k member => ((roster k).mp member).1
  exact card_sdiff_from_counts _ _ subset canonicalJobs_card count

theorem diameter_twenty_of_remaining_with_exact_six
    (five : ∀ w : List Turn, validWordKey w ∈ remainingFiveTurnCases → SolvedBy 20 (eval action w))
    (six : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases → SolvedBy 20 (eval action w))
    (deeper : ∀ w : List Turn, validWordKey w ∈ remainingBeyondSixTurnCases → SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_twenty_of_remaining_coset_cases five fun w member => ?_
  obtain ⟨uncovered, beyondFive⟩ := Finset.mem_erase.mp member
  obtain ⟨canonical, noFive⟩ := Finset.mem_sdiff.mp beyondFive
  by_cases withinSix : validWordKey w ∈ sixTurnRosterKeys
  · exact six w (Finset.mem_erase.mpr ⟨uncovered, Finset.mem_sdiff.mpr ⟨withinSix, noFive⟩⟩)
  · exact deeper w (Finset.mem_sdiff.mpr ⟨canonical, withinSix⟩)

end Rubik.Cube.Odd.HTM.KernelCover
