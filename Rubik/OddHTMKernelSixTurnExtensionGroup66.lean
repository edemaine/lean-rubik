module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup66Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 660 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 661 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 662 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 663 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 664 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 665 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 666 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 667 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 668 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup66Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 669 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup66_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 66 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup66Block0_checked
  · exact sixTurnExtensionGroup66Block1_checked
  · exact sixTurnExtensionGroup66Block2_checked
  · exact sixTurnExtensionGroup66Block3_checked
  · exact sixTurnExtensionGroup66Block4_checked
  · exact sixTurnExtensionGroup66Block5_checked
  · exact sixTurnExtensionGroup66Block6_checked
  · exact sixTurnExtensionGroup66Block7_checked
  · exact sixTurnExtensionGroup66Block8_checked
  · exact sixTurnExtensionGroup66Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
