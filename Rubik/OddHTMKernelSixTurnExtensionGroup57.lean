module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup57Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 570 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 571 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 572 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 573 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 574 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 575 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 576 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 577 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 578 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup57Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 579 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup57_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 57 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup57Block0_checked
  · exact sixTurnExtensionGroup57Block1_checked
  · exact sixTurnExtensionGroup57Block2_checked
  · exact sixTurnExtensionGroup57Block3_checked
  · exact sixTurnExtensionGroup57Block4_checked
  · exact sixTurnExtensionGroup57Block5_checked
  · exact sixTurnExtensionGroup57Block6_checked
  · exact sixTurnExtensionGroup57Block7_checked
  · exact sixTurnExtensionGroup57Block8_checked
  · exact sixTurnExtensionGroup57Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
