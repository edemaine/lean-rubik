module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup40Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 400 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 401 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 402 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 403 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 404 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 405 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 406 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 407 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 408 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup40Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 409 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup40_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 40 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup40Block0_checked
  · exact sixTurnExtensionGroup40Block1_checked
  · exact sixTurnExtensionGroup40Block2_checked
  · exact sixTurnExtensionGroup40Block3_checked
  · exact sixTurnExtensionGroup40Block4_checked
  · exact sixTurnExtensionGroup40Block5_checked
  · exact sixTurnExtensionGroup40Block6_checked
  · exact sixTurnExtensionGroup40Block7_checked
  · exact sixTurnExtensionGroup40Block8_checked
  · exact sixTurnExtensionGroup40Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
