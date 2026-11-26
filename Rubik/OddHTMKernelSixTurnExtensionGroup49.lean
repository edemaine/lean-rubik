module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup49Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 490 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 491 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 492 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 493 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 494 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 495 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 496 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 497 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 498 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup49Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 499 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup49_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 49 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup49Block0_checked
  · exact sixTurnExtensionGroup49Block1_checked
  · exact sixTurnExtensionGroup49Block2_checked
  · exact sixTurnExtensionGroup49Block3_checked
  · exact sixTurnExtensionGroup49Block4_checked
  · exact sixTurnExtensionGroup49Block5_checked
  · exact sixTurnExtensionGroup49Block6_checked
  · exact sixTurnExtensionGroup49Block7_checked
  · exact sixTurnExtensionGroup49Block8_checked
  · exact sixTurnExtensionGroup49Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
