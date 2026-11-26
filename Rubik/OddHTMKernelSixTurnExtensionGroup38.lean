module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup38Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 380 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 381 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 382 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 383 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 384 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 385 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 386 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 387 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 388 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup38Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 389 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup38_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 38 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup38Block0_checked
  · exact sixTurnExtensionGroup38Block1_checked
  · exact sixTurnExtensionGroup38Block2_checked
  · exact sixTurnExtensionGroup38Block3_checked
  · exact sixTurnExtensionGroup38Block4_checked
  · exact sixTurnExtensionGroup38Block5_checked
  · exact sixTurnExtensionGroup38Block6_checked
  · exact sixTurnExtensionGroup38Block7_checked
  · exact sixTurnExtensionGroup38Block8_checked
  · exact sixTurnExtensionGroup38Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
