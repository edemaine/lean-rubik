module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup93Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 930 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 931 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 932 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 933 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 934 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 935 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 936 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 937 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 938 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup93Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 939 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup93_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 93 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup93Block0_checked
  · exact sixTurnExtensionGroup93Block1_checked
  · exact sixTurnExtensionGroup93Block2_checked
  · exact sixTurnExtensionGroup93Block3_checked
  · exact sixTurnExtensionGroup93Block4_checked
  · exact sixTurnExtensionGroup93Block5_checked
  · exact sixTurnExtensionGroup93Block6_checked
  · exact sixTurnExtensionGroup93Block7_checked
  · exact sixTurnExtensionGroup93Block8_checked
  · exact sixTurnExtensionGroup93Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
