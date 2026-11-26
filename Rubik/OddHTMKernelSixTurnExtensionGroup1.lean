module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup1Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 10 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 11 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 12 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 13 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 14 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 15 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 16 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 17 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 18 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup1Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 19 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup1_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 1 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup1Block0_checked
  · exact sixTurnExtensionGroup1Block1_checked
  · exact sixTurnExtensionGroup1Block2_checked
  · exact sixTurnExtensionGroup1Block3_checked
  · exact sixTurnExtensionGroup1Block4_checked
  · exact sixTurnExtensionGroup1Block5_checked
  · exact sixTurnExtensionGroup1Block6_checked
  · exact sixTurnExtensionGroup1Block7_checked
  · exact sixTurnExtensionGroup1Block8_checked
  · exact sixTurnExtensionGroup1Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
