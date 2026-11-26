module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup94Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 940 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 941 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 942 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 943 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 944 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 945 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 946 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 947 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 948 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup94Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 949 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup94_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 94 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup94Block0_checked
  · exact sixTurnExtensionGroup94Block1_checked
  · exact sixTurnExtensionGroup94Block2_checked
  · exact sixTurnExtensionGroup94Block3_checked
  · exact sixTurnExtensionGroup94Block4_checked
  · exact sixTurnExtensionGroup94Block5_checked
  · exact sixTurnExtensionGroup94Block6_checked
  · exact sixTurnExtensionGroup94Block7_checked
  · exact sixTurnExtensionGroup94Block8_checked
  · exact sixTurnExtensionGroup94Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
