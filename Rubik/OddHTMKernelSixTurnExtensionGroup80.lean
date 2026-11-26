module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup80Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 800 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 801 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 802 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 803 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 804 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 805 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 806 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 807 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 808 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup80Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 809 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup80_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 80 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup80Block0_checked
  · exact sixTurnExtensionGroup80Block1_checked
  · exact sixTurnExtensionGroup80Block2_checked
  · exact sixTurnExtensionGroup80Block3_checked
  · exact sixTurnExtensionGroup80Block4_checked
  · exact sixTurnExtensionGroup80Block5_checked
  · exact sixTurnExtensionGroup80Block6_checked
  · exact sixTurnExtensionGroup80Block7_checked
  · exact sixTurnExtensionGroup80Block8_checked
  · exact sixTurnExtensionGroup80Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
