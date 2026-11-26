module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup29Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 290 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 291 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 292 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 293 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 294 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 295 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 296 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 297 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 298 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup29Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 299 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup29_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 29 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup29Block0_checked
  · exact sixTurnExtensionGroup29Block1_checked
  · exact sixTurnExtensionGroup29Block2_checked
  · exact sixTurnExtensionGroup29Block3_checked
  · exact sixTurnExtensionGroup29Block4_checked
  · exact sixTurnExtensionGroup29Block5_checked
  · exact sixTurnExtensionGroup29Block6_checked
  · exact sixTurnExtensionGroup29Block7_checked
  · exact sixTurnExtensionGroup29Block8_checked
  · exact sixTurnExtensionGroup29Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
