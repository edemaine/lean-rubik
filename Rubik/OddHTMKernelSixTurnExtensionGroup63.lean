module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup63Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 630 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 631 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 632 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 633 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 634 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 635 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 636 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 637 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 638 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup63Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 639 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup63_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 63 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup63Block0_checked
  · exact sixTurnExtensionGroup63Block1_checked
  · exact sixTurnExtensionGroup63Block2_checked
  · exact sixTurnExtensionGroup63Block3_checked
  · exact sixTurnExtensionGroup63Block4_checked
  · exact sixTurnExtensionGroup63Block5_checked
  · exact sixTurnExtensionGroup63Block6_checked
  · exact sixTurnExtensionGroup63Block7_checked
  · exact sixTurnExtensionGroup63Block8_checked
  · exact sixTurnExtensionGroup63Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
