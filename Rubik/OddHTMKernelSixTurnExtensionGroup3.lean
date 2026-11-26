module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup3Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 30 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 31 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 32 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 33 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 34 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 35 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 36 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 37 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 38 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup3Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 39 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup3_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 3 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup3Block0_checked
  · exact sixTurnExtensionGroup3Block1_checked
  · exact sixTurnExtensionGroup3Block2_checked
  · exact sixTurnExtensionGroup3Block3_checked
  · exact sixTurnExtensionGroup3Block4_checked
  · exact sixTurnExtensionGroup3Block5_checked
  · exact sixTurnExtensionGroup3Block6_checked
  · exact sixTurnExtensionGroup3Block7_checked
  · exact sixTurnExtensionGroup3Block8_checked
  · exact sixTurnExtensionGroup3Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
