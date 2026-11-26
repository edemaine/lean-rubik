module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup73Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 730 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 731 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 732 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 733 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 734 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 735 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 736 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 737 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 738 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup73Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 739 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup73_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 73 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup73Block0_checked
  · exact sixTurnExtensionGroup73Block1_checked
  · exact sixTurnExtensionGroup73Block2_checked
  · exact sixTurnExtensionGroup73Block3_checked
  · exact sixTurnExtensionGroup73Block4_checked
  · exact sixTurnExtensionGroup73Block5_checked
  · exact sixTurnExtensionGroup73Block6_checked
  · exact sixTurnExtensionGroup73Block7_checked
  · exact sixTurnExtensionGroup73Block8_checked
  · exact sixTurnExtensionGroup73Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
