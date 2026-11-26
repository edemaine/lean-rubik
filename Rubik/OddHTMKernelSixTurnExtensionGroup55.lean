module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup55Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 550 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 551 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 552 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 553 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 554 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 555 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 556 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 557 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 558 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup55Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 559 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup55_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 55 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup55Block0_checked
  · exact sixTurnExtensionGroup55Block1_checked
  · exact sixTurnExtensionGroup55Block2_checked
  · exact sixTurnExtensionGroup55Block3_checked
  · exact sixTurnExtensionGroup55Block4_checked
  · exact sixTurnExtensionGroup55Block5_checked
  · exact sixTurnExtensionGroup55Block6_checked
  · exact sixTurnExtensionGroup55Block7_checked
  · exact sixTurnExtensionGroup55Block8_checked
  · exact sixTurnExtensionGroup55Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
