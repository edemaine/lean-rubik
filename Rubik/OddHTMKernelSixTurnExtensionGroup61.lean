module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup61Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 610 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 611 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 612 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 613 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 614 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 615 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 616 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 617 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 618 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup61Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 619 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup61_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 61 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup61Block0_checked
  · exact sixTurnExtensionGroup61Block1_checked
  · exact sixTurnExtensionGroup61Block2_checked
  · exact sixTurnExtensionGroup61Block3_checked
  · exact sixTurnExtensionGroup61Block4_checked
  · exact sixTurnExtensionGroup61Block5_checked
  · exact sixTurnExtensionGroup61Block6_checked
  · exact sixTurnExtensionGroup61Block7_checked
  · exact sixTurnExtensionGroup61Block8_checked
  · exact sixTurnExtensionGroup61Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
