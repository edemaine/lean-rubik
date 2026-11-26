module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup23Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 230 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 231 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 232 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 233 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 234 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 235 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 236 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 237 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 238 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup23Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 239 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup23_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 23 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup23Block0_checked
  · exact sixTurnExtensionGroup23Block1_checked
  · exact sixTurnExtensionGroup23Block2_checked
  · exact sixTurnExtensionGroup23Block3_checked
  · exact sixTurnExtensionGroup23Block4_checked
  · exact sixTurnExtensionGroup23Block5_checked
  · exact sixTurnExtensionGroup23Block6_checked
  · exact sixTurnExtensionGroup23Block7_checked
  · exact sixTurnExtensionGroup23Block8_checked
  · exact sixTurnExtensionGroup23Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
