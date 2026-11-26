module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup50Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 500 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 501 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 502 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 503 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 504 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 505 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 506 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 507 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 508 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup50Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 509 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup50_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 50 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup50Block0_checked
  · exact sixTurnExtensionGroup50Block1_checked
  · exact sixTurnExtensionGroup50Block2_checked
  · exact sixTurnExtensionGroup50Block3_checked
  · exact sixTurnExtensionGroup50Block4_checked
  · exact sixTurnExtensionGroup50Block5_checked
  · exact sixTurnExtensionGroup50Block6_checked
  · exact sixTurnExtensionGroup50Block7_checked
  · exact sixTurnExtensionGroup50Block8_checked
  · exact sixTurnExtensionGroup50Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
