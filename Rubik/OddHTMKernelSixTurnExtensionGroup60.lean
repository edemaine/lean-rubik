module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup60Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 600 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 601 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 602 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 603 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 604 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 605 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 606 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 607 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 608 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup60Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 609 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup60_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 60 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup60Block0_checked
  · exact sixTurnExtensionGroup60Block1_checked
  · exact sixTurnExtensionGroup60Block2_checked
  · exact sixTurnExtensionGroup60Block3_checked
  · exact sixTurnExtensionGroup60Block4_checked
  · exact sixTurnExtensionGroup60Block5_checked
  · exact sixTurnExtensionGroup60Block6_checked
  · exact sixTurnExtensionGroup60Block7_checked
  · exact sixTurnExtensionGroup60Block8_checked
  · exact sixTurnExtensionGroup60Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
