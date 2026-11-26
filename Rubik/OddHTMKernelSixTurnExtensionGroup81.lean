module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup81Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 810 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 811 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 812 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 813 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 814 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 815 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 816 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 817 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 818 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup81Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 819 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup81_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 81 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup81Block0_checked
  · exact sixTurnExtensionGroup81Block1_checked
  · exact sixTurnExtensionGroup81Block2_checked
  · exact sixTurnExtensionGroup81Block3_checked
  · exact sixTurnExtensionGroup81Block4_checked
  · exact sixTurnExtensionGroup81Block5_checked
  · exact sixTurnExtensionGroup81Block6_checked
  · exact sixTurnExtensionGroup81Block7_checked
  · exact sixTurnExtensionGroup81Block8_checked
  · exact sixTurnExtensionGroup81Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
