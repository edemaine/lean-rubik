module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup72Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 720 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 721 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 722 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 723 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 724 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 725 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 726 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 727 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 728 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup72Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 729 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup72_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 72 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup72Block0_checked
  · exact sixTurnExtensionGroup72Block1_checked
  · exact sixTurnExtensionGroup72Block2_checked
  · exact sixTurnExtensionGroup72Block3_checked
  · exact sixTurnExtensionGroup72Block4_checked
  · exact sixTurnExtensionGroup72Block5_checked
  · exact sixTurnExtensionGroup72Block6_checked
  · exact sixTurnExtensionGroup72Block7_checked
  · exact sixTurnExtensionGroup72Block8_checked
  · exact sixTurnExtensionGroup72Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
