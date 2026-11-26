module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup47Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 470 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 471 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 472 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 473 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 474 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 475 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 476 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 477 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 478 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup47Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 479 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup47_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 47 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup47Block0_checked
  · exact sixTurnExtensionGroup47Block1_checked
  · exact sixTurnExtensionGroup47Block2_checked
  · exact sixTurnExtensionGroup47Block3_checked
  · exact sixTurnExtensionGroup47Block4_checked
  · exact sixTurnExtensionGroup47Block5_checked
  · exact sixTurnExtensionGroup47Block6_checked
  · exact sixTurnExtensionGroup47Block7_checked
  · exact sixTurnExtensionGroup47Block8_checked
  · exact sixTurnExtensionGroup47Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
