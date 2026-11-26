module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup2Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 20 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 21 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 22 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 23 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 24 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 25 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 26 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 27 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 28 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup2Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 29 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup2_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 2 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup2Block0_checked
  · exact sixTurnExtensionGroup2Block1_checked
  · exact sixTurnExtensionGroup2Block2_checked
  · exact sixTurnExtensionGroup2Block3_checked
  · exact sixTurnExtensionGroup2Block4_checked
  · exact sixTurnExtensionGroup2Block5_checked
  · exact sixTurnExtensionGroup2Block6_checked
  · exact sixTurnExtensionGroup2Block7_checked
  · exact sixTurnExtensionGroup2Block8_checked
  · exact sixTurnExtensionGroup2Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
