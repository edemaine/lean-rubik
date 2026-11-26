module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup42Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 420 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 421 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 422 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 423 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 424 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 425 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 426 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 427 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 428 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup42Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 429 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup42_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 42 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup42Block0_checked
  · exact sixTurnExtensionGroup42Block1_checked
  · exact sixTurnExtensionGroup42Block2_checked
  · exact sixTurnExtensionGroup42Block3_checked
  · exact sixTurnExtensionGroup42Block4_checked
  · exact sixTurnExtensionGroup42Block5_checked
  · exact sixTurnExtensionGroup42Block6_checked
  · exact sixTurnExtensionGroup42Block7_checked
  · exact sixTurnExtensionGroup42Block8_checked
  · exact sixTurnExtensionGroup42Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
