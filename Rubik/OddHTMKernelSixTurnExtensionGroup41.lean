module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup41Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 410 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 411 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 412 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 413 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 414 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 415 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 416 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 417 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 418 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup41Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 419 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup41_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 41 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup41Block0_checked
  · exact sixTurnExtensionGroup41Block1_checked
  · exact sixTurnExtensionGroup41Block2_checked
  · exact sixTurnExtensionGroup41Block3_checked
  · exact sixTurnExtensionGroup41Block4_checked
  · exact sixTurnExtensionGroup41Block5_checked
  · exact sixTurnExtensionGroup41Block6_checked
  · exact sixTurnExtensionGroup41Block7_checked
  · exact sixTurnExtensionGroup41Block8_checked
  · exact sixTurnExtensionGroup41Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
