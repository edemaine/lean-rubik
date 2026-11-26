module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup65Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 650 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 651 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 652 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 653 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 654 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 655 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 656 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 657 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 658 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup65Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 659 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup65_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 65 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup65Block0_checked
  · exact sixTurnExtensionGroup65Block1_checked
  · exact sixTurnExtensionGroup65Block2_checked
  · exact sixTurnExtensionGroup65Block3_checked
  · exact sixTurnExtensionGroup65Block4_checked
  · exact sixTurnExtensionGroup65Block5_checked
  · exact sixTurnExtensionGroup65Block6_checked
  · exact sixTurnExtensionGroup65Block7_checked
  · exact sixTurnExtensionGroup65Block8_checked
  · exact sixTurnExtensionGroup65Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
