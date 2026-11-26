module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup89Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 890 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 891 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 892 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 893 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 894 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 895 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 896 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 897 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 898 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup89Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 899 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup89_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 89 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup89Block0_checked
  · exact sixTurnExtensionGroup89Block1_checked
  · exact sixTurnExtensionGroup89Block2_checked
  · exact sixTurnExtensionGroup89Block3_checked
  · exact sixTurnExtensionGroup89Block4_checked
  · exact sixTurnExtensionGroup89Block5_checked
  · exact sixTurnExtensionGroup89Block6_checked
  · exact sixTurnExtensionGroup89Block7_checked
  · exact sixTurnExtensionGroup89Block8_checked
  · exact sixTurnExtensionGroup89Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
