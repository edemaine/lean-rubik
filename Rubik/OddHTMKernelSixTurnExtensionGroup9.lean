module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup9Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 90 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 91 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 92 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 93 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 94 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 95 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 96 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 97 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 98 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup9Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 99 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup9_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 9 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup9Block0_checked
  · exact sixTurnExtensionGroup9Block1_checked
  · exact sixTurnExtensionGroup9Block2_checked
  · exact sixTurnExtensionGroup9Block3_checked
  · exact sixTurnExtensionGroup9Block4_checked
  · exact sixTurnExtensionGroup9Block5_checked
  · exact sixTurnExtensionGroup9Block6_checked
  · exact sixTurnExtensionGroup9Block7_checked
  · exact sixTurnExtensionGroup9Block8_checked
  · exact sixTurnExtensionGroup9Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
