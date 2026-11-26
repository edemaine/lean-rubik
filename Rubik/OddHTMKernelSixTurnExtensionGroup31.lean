module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup31Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 310 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 311 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 312 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 313 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 314 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 315 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 316 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 317 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 318 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup31Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 319 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup31_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 31 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup31Block0_checked
  · exact sixTurnExtensionGroup31Block1_checked
  · exact sixTurnExtensionGroup31Block2_checked
  · exact sixTurnExtensionGroup31Block3_checked
  · exact sixTurnExtensionGroup31Block4_checked
  · exact sixTurnExtensionGroup31Block5_checked
  · exact sixTurnExtensionGroup31Block6_checked
  · exact sixTurnExtensionGroup31Block7_checked
  · exact sixTurnExtensionGroup31Block8_checked
  · exact sixTurnExtensionGroup31Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
