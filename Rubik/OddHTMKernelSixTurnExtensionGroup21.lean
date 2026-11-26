module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup21Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 210 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 211 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 212 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 213 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 214 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 215 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 216 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 217 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 218 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup21Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 219 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup21_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 21 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup21Block0_checked
  · exact sixTurnExtensionGroup21Block1_checked
  · exact sixTurnExtensionGroup21Block2_checked
  · exact sixTurnExtensionGroup21Block3_checked
  · exact sixTurnExtensionGroup21Block4_checked
  · exact sixTurnExtensionGroup21Block5_checked
  · exact sixTurnExtensionGroup21Block6_checked
  · exact sixTurnExtensionGroup21Block7_checked
  · exact sixTurnExtensionGroup21Block8_checked
  · exact sixTurnExtensionGroup21Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
