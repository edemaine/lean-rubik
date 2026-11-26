module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup58Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 580 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 581 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 582 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 583 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 584 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 585 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 586 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 587 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 588 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup58Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 589 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup58_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 58 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup58Block0_checked
  · exact sixTurnExtensionGroup58Block1_checked
  · exact sixTurnExtensionGroup58Block2_checked
  · exact sixTurnExtensionGroup58Block3_checked
  · exact sixTurnExtensionGroup58Block4_checked
  · exact sixTurnExtensionGroup58Block5_checked
  · exact sixTurnExtensionGroup58Block6_checked
  · exact sixTurnExtensionGroup58Block7_checked
  · exact sixTurnExtensionGroup58Block8_checked
  · exact sixTurnExtensionGroup58Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
