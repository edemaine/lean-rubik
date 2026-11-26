module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup71Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 710 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 711 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 712 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 713 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 714 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 715 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 716 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 717 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 718 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup71Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 719 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup71_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 71 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup71Block0_checked
  · exact sixTurnExtensionGroup71Block1_checked
  · exact sixTurnExtensionGroup71Block2_checked
  · exact sixTurnExtensionGroup71Block3_checked
  · exact sixTurnExtensionGroup71Block4_checked
  · exact sixTurnExtensionGroup71Block5_checked
  · exact sixTurnExtensionGroup71Block6_checked
  · exact sixTurnExtensionGroup71Block7_checked
  · exact sixTurnExtensionGroup71Block8_checked
  · exact sixTurnExtensionGroup71Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
