module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup36Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 360 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 361 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 362 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 363 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 364 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 365 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 366 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 367 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 368 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup36Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 369 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup36_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 36 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup36Block0_checked
  · exact sixTurnExtensionGroup36Block1_checked
  · exact sixTurnExtensionGroup36Block2_checked
  · exact sixTurnExtensionGroup36Block3_checked
  · exact sixTurnExtensionGroup36Block4_checked
  · exact sixTurnExtensionGroup36Block5_checked
  · exact sixTurnExtensionGroup36Block6_checked
  · exact sixTurnExtensionGroup36Block7_checked
  · exact sixTurnExtensionGroup36Block8_checked
  · exact sixTurnExtensionGroup36Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
