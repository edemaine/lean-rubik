module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup8Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 80 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 81 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 82 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 83 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 84 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 85 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 86 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 87 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 88 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup8Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 89 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup8_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 8 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup8Block0_checked
  · exact sixTurnExtensionGroup8Block1_checked
  · exact sixTurnExtensionGroup8Block2_checked
  · exact sixTurnExtensionGroup8Block3_checked
  · exact sixTurnExtensionGroup8Block4_checked
  · exact sixTurnExtensionGroup8Block5_checked
  · exact sixTurnExtensionGroup8Block6_checked
  · exact sixTurnExtensionGroup8Block7_checked
  · exact sixTurnExtensionGroup8Block8_checked
  · exact sixTurnExtensionGroup8Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
