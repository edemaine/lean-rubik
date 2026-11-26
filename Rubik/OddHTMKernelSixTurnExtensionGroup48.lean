module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup48Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 480 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 481 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 482 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 483 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 484 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 485 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 486 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 487 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 488 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup48Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 489 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup48_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 48 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup48Block0_checked
  · exact sixTurnExtensionGroup48Block1_checked
  · exact sixTurnExtensionGroup48Block2_checked
  · exact sixTurnExtensionGroup48Block3_checked
  · exact sixTurnExtensionGroup48Block4_checked
  · exact sixTurnExtensionGroup48Block5_checked
  · exact sixTurnExtensionGroup48Block6_checked
  · exact sixTurnExtensionGroup48Block7_checked
  · exact sixTurnExtensionGroup48Block8_checked
  · exact sixTurnExtensionGroup48Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
