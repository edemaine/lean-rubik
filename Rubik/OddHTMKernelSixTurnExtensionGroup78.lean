module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup78Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 780 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 781 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 782 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 783 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 784 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 785 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 786 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 787 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 788 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup78Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 789 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup78_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 78 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup78Block0_checked
  · exact sixTurnExtensionGroup78Block1_checked
  · exact sixTurnExtensionGroup78Block2_checked
  · exact sixTurnExtensionGroup78Block3_checked
  · exact sixTurnExtensionGroup78Block4_checked
  · exact sixTurnExtensionGroup78Block5_checked
  · exact sixTurnExtensionGroup78Block6_checked
  · exact sixTurnExtensionGroup78Block7_checked
  · exact sixTurnExtensionGroup78Block8_checked
  · exact sixTurnExtensionGroup78Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
