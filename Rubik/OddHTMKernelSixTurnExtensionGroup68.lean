module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup68Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 680 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 681 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 682 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 683 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 684 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 685 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 686 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 687 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 688 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup68Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 689 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup68_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 68 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup68Block0_checked
  · exact sixTurnExtensionGroup68Block1_checked
  · exact sixTurnExtensionGroup68Block2_checked
  · exact sixTurnExtensionGroup68Block3_checked
  · exact sixTurnExtensionGroup68Block4_checked
  · exact sixTurnExtensionGroup68Block5_checked
  · exact sixTurnExtensionGroup68Block6_checked
  · exact sixTurnExtensionGroup68Block7_checked
  · exact sixTurnExtensionGroup68Block8_checked
  · exact sixTurnExtensionGroup68Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
