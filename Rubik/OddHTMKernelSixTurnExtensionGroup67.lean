module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup67Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 670 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 671 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 672 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 673 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 674 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 675 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 676 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 677 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 678 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup67Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 679 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup67_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 67 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup67Block0_checked
  · exact sixTurnExtensionGroup67Block1_checked
  · exact sixTurnExtensionGroup67Block2_checked
  · exact sixTurnExtensionGroup67Block3_checked
  · exact sixTurnExtensionGroup67Block4_checked
  · exact sixTurnExtensionGroup67Block5_checked
  · exact sixTurnExtensionGroup67Block6_checked
  · exact sixTurnExtensionGroup67Block7_checked
  · exact sixTurnExtensionGroup67Block8_checked
  · exact sixTurnExtensionGroup67Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
