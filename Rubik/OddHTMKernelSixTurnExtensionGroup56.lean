module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup56Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 560 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 561 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 562 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 563 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 564 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 565 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 566 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 567 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 568 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup56Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 569 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup56_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 56 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup56Block0_checked
  · exact sixTurnExtensionGroup56Block1_checked
  · exact sixTurnExtensionGroup56Block2_checked
  · exact sixTurnExtensionGroup56Block3_checked
  · exact sixTurnExtensionGroup56Block4_checked
  · exact sixTurnExtensionGroup56Block5_checked
  · exact sixTurnExtensionGroup56Block6_checked
  · exact sixTurnExtensionGroup56Block7_checked
  · exact sixTurnExtensionGroup56Block8_checked
  · exact sixTurnExtensionGroup56Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
