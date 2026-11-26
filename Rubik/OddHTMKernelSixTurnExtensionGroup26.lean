module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup26Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 260 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 261 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 262 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 263 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 264 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 265 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 266 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 267 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 268 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup26Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 269 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup26_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 26 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup26Block0_checked
  · exact sixTurnExtensionGroup26Block1_checked
  · exact sixTurnExtensionGroup26Block2_checked
  · exact sixTurnExtensionGroup26Block3_checked
  · exact sixTurnExtensionGroup26Block4_checked
  · exact sixTurnExtensionGroup26Block5_checked
  · exact sixTurnExtensionGroup26Block6_checked
  · exact sixTurnExtensionGroup26Block7_checked
  · exact sixTurnExtensionGroup26Block8_checked
  · exact sixTurnExtensionGroup26Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
