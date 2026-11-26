module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup28Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 280 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 281 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 282 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 283 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 284 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 285 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 286 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 287 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 288 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup28Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 289 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup28_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 28 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup28Block0_checked
  · exact sixTurnExtensionGroup28Block1_checked
  · exact sixTurnExtensionGroup28Block2_checked
  · exact sixTurnExtensionGroup28Block3_checked
  · exact sixTurnExtensionGroup28Block4_checked
  · exact sixTurnExtensionGroup28Block5_checked
  · exact sixTurnExtensionGroup28Block6_checked
  · exact sixTurnExtensionGroup28Block7_checked
  · exact sixTurnExtensionGroup28Block8_checked
  · exact sixTurnExtensionGroup28Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
