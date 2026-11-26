module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup74Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 740 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 741 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 742 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 743 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 744 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 745 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 746 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 747 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 748 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup74Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 749 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup74_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 74 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup74Block0_checked
  · exact sixTurnExtensionGroup74Block1_checked
  · exact sixTurnExtensionGroup74Block2_checked
  · exact sixTurnExtensionGroup74Block3_checked
  · exact sixTurnExtensionGroup74Block4_checked
  · exact sixTurnExtensionGroup74Block5_checked
  · exact sixTurnExtensionGroup74Block6_checked
  · exact sixTurnExtensionGroup74Block7_checked
  · exact sixTurnExtensionGroup74Block8_checked
  · exact sixTurnExtensionGroup74Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
