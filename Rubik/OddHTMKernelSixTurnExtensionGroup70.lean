module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup70Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 700 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 701 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 702 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 703 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 704 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 705 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 706 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 707 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 708 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup70Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 709 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup70_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 70 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup70Block0_checked
  · exact sixTurnExtensionGroup70Block1_checked
  · exact sixTurnExtensionGroup70Block2_checked
  · exact sixTurnExtensionGroup70Block3_checked
  · exact sixTurnExtensionGroup70Block4_checked
  · exact sixTurnExtensionGroup70Block5_checked
  · exact sixTurnExtensionGroup70Block6_checked
  · exact sixTurnExtensionGroup70Block7_checked
  · exact sixTurnExtensionGroup70Block8_checked
  · exact sixTurnExtensionGroup70Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
