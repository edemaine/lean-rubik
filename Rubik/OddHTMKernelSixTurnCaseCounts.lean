module

public import Rubik.OddHTMKernelSixTurnCasePartition
public import Rubik.OddHTMKernelSixTurnRosterChecked

/-! Count the twenty-turn cover obligations after splitting at six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
attribute [local irreducible] canonicalJobs fiveTurnRosterKeys sixTurnRosterKeys

theorem remainingExactSixTurnCases_card : remainingExactSixTurnCases.card = 26023 :=
  remainingExactSixTurnCases_card_of_roster mem_sixTurnRosterKeys_iff sixTurnFreshKeys_card

theorem remainingBeyondSixTurnCases_card : remainingBeyondSixTurnCases.card = 55853929 :=
  remainingBeyondSixTurnCases_card_of_roster mem_sixTurnRosterKeys_iff sixTurnRosterKeys_card

theorem mem_remainingExactSixTurnCases_iff (k : ValidJobKey) :
    k ∈ remainingExactSixTurnCases ↔ k ∈ canonicalJobs ∧ k ≠ depthSixADMPADKey ∧
      (∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = k) ∧
      ¬ ∃ w : List Turn, w.length ≤ 5 ∧ validWordKey w = k := by
  simp only [remainingExactSixTurnCases, Finset.mem_erase, Finset.mem_sdiff,
    mem_sixTurnRosterKeys_iff, mem_fiveTurnRosterKeys_iff]
  constructor
  · rintro ⟨different, ⟨canonical, six⟩, noFive⟩
    exact ⟨canonical, different, six, fun five => noFive ⟨canonical, five⟩⟩
  · rintro ⟨canonical, different, six, noFive⟩
    exact ⟨different, ⟨canonical, six⟩, fun five => noFive five.2⟩

theorem mem_remainingBeyondSixTurnCases_iff (k : ValidJobKey) :
    k ∈ remainingBeyondSixTurnCases ↔ k ∈ canonicalJobs ∧
      ¬ ∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = k := by
  simp only [remainingBeyondSixTurnCases, Finset.mem_sdiff, mem_sixTurnRosterKeys_iff]
  constructor
  · rintro ⟨canonical, gap⟩
    exact ⟨canonical, fun six => gap ⟨canonical, six⟩⟩
  · rintro ⟨canonical, gap⟩
    exact ⟨canonical, fun six => gap six.2⟩

end Rubik.Cube.Odd.HTM.KernelCover
