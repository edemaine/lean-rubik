module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup59Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 590 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 591 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 592 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 593 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 594 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 595 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 596 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 597 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 598 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup59Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 599 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup59_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 59 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup59Block0_checked
  · exact sixTurnExtensionGroup59Block1_checked
  · exact sixTurnExtensionGroup59Block2_checked
  · exact sixTurnExtensionGroup59Block3_checked
  · exact sixTurnExtensionGroup59Block4_checked
  · exact sixTurnExtensionGroup59Block5_checked
  · exact sixTurnExtensionGroup59Block6_checked
  · exact sixTurnExtensionGroup59Block7_checked
  · exact sixTurnExtensionGroup59Block8_checked
  · exact sixTurnExtensionGroup59Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
