module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup37Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 370 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 371 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 372 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 373 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 374 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 375 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 376 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 377 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 378 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup37Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 379 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup37_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 37 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup37Block0_checked
  · exact sixTurnExtensionGroup37Block1_checked
  · exact sixTurnExtensionGroup37Block2_checked
  · exact sixTurnExtensionGroup37Block3_checked
  · exact sixTurnExtensionGroup37Block4_checked
  · exact sixTurnExtensionGroup37Block5_checked
  · exact sixTurnExtensionGroup37Block6_checked
  · exact sixTurnExtensionGroup37Block7_checked
  · exact sixTurnExtensionGroup37Block8_checked
  · exact sixTurnExtensionGroup37Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
