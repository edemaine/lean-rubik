module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup90Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 900 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 901 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 902 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 903 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 904 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 905 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 906 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 907 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 908 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup90Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 909 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup90_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 90 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup90Block0_checked
  · exact sixTurnExtensionGroup90Block1_checked
  · exact sixTurnExtensionGroup90Block2_checked
  · exact sixTurnExtensionGroup90Block3_checked
  · exact sixTurnExtensionGroup90Block4_checked
  · exact sixTurnExtensionGroup90Block5_checked
  · exact sixTurnExtensionGroup90Block6_checked
  · exact sixTurnExtensionGroup90Block7_checked
  · exact sixTurnExtensionGroup90Block8_checked
  · exact sixTurnExtensionGroup90Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
