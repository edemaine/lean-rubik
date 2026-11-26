module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup100Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1000 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1001 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1002 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1003 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1004 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1005 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1006 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1007 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1008 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup100Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1009 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup100_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 100 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup100Block0_checked
  · exact sixTurnExtensionGroup100Block1_checked
  · exact sixTurnExtensionGroup100Block2_checked
  · exact sixTurnExtensionGroup100Block3_checked
  · exact sixTurnExtensionGroup100Block4_checked
  · exact sixTurnExtensionGroup100Block5_checked
  · exact sixTurnExtensionGroup100Block6_checked
  · exact sixTurnExtensionGroup100Block7_checked
  · exact sixTurnExtensionGroup100Block8_checked
  · exact sixTurnExtensionGroup100Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
