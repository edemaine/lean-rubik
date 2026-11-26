module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup43Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 430 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 431 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 432 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 433 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 434 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 435 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 436 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 437 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 438 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup43Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 439 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup43_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 43 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup43Block0_checked
  · exact sixTurnExtensionGroup43Block1_checked
  · exact sixTurnExtensionGroup43Block2_checked
  · exact sixTurnExtensionGroup43Block3_checked
  · exact sixTurnExtensionGroup43Block4_checked
  · exact sixTurnExtensionGroup43Block5_checked
  · exact sixTurnExtensionGroup43Block6_checked
  · exact sixTurnExtensionGroup43Block7_checked
  · exact sixTurnExtensionGroup43Block8_checked
  · exact sixTurnExtensionGroup43Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
