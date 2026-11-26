module

public import Rubik.OddHTMKernelSixTurnRecordChecked
public import Rubik.OddHTMKernelSixTurnExtensionChecked
public import Rubik.OddHTMKernelFiveTurnAxial
public import Rubik.OddHTMKernelFiveTurnRoster
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys sixTurnRosterKeys

private theorem sixTurnRosterWitnesses : SixTurnWitnessesChecked ∧ StrictMono sixTurnRosterRank :=
  checkSixTurnRosterRecords_sound sixTurnRecords_checked

private theorem sixTurnRosterExtensionHints : SixTurnExtensionHintsChecked := by
  intro base turn
  have row := sixTurnExtensions_checked base
  exact checkSixTurnExtensionAt_sound base (sixTurnExtensionCodes base) turn
    (List.all_eq_true.mp row turn (List.mem_finRange turn))

/-- The saved witnesses and valid extensions enumerate exactly the selected six-turn roster. -/
theorem mem_sixTurnRosterKeys_iff (key : ValidJobKey) :
    key ∈ sixTurnRosterKeys ↔ key ∈ canonicalJobs ∧
      ∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = key :=
  sixTurnRosterKeys_iff_of_checked sixTurnRosterWitnesses.1 fiveTurnAxialWords_sound
    sixTurnRosterExtensionHints key

theorem sixTurnRosterKeys_card : sixTurnRosterKeys.card = 28367 :=
  sixTurnRosterKeys_card_of_sorted sixTurnRosterWitnesses.1 sixTurnRosterWitnesses.2

theorem fiveTurnRosterKeys_subset_sixTurn : fiveTurnRosterKeys ⊆ sixTurnRosterKeys := by
  intro key member
  obtain ⟨canonical, w, length, key_eq⟩ := (mem_fiveTurnRosterKeys_iff key).mp member
  exact (mem_sixTurnRosterKeys_iff key).mpr ⟨canonical, w, length.trans (by decide), key_eq⟩

theorem sixTurnFreshKeys_card : (sixTurnRosterKeys \ fiveTurnRosterKeys).card = 26024 :=
  card_sdiff_from_counts _ _ fiveTurnRosterKeys_subset_sixTurn sixTurnRosterKeys_card fiveTurnRosterKeys_card

end Rubik.Cube.Odd.HTM.KernelCover
