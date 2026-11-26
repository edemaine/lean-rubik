module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup54Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 540 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 541 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 542 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 543 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 544 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 545 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 546 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 547 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 548 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup54Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 549 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup54_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 54 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup54Block0_checked
  · exact sixTurnExtensionGroup54Block1_checked
  · exact sixTurnExtensionGroup54Block2_checked
  · exact sixTurnExtensionGroup54Block3_checked
  · exact sixTurnExtensionGroup54Block4_checked
  · exact sixTurnExtensionGroup54Block5_checked
  · exact sixTurnExtensionGroup54Block6_checked
  · exact sixTurnExtensionGroup54Block7_checked
  · exact sixTurnExtensionGroup54Block8_checked
  · exact sixTurnExtensionGroup54Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
