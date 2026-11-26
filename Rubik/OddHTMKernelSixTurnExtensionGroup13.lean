module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup13Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 130 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 131 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 132 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 133 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 134 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 135 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 136 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 137 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 138 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup13Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 139 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup13_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 13 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup13Block0_checked
  · exact sixTurnExtensionGroup13Block1_checked
  · exact sixTurnExtensionGroup13Block2_checked
  · exact sixTurnExtensionGroup13Block3_checked
  · exact sixTurnExtensionGroup13Block4_checked
  · exact sixTurnExtensionGroup13Block5_checked
  · exact sixTurnExtensionGroup13Block6_checked
  · exact sixTurnExtensionGroup13Block7_checked
  · exact sixTurnExtensionGroup13Block8_checked
  · exact sixTurnExtensionGroup13Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
