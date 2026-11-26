module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup11Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 110 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 111 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 112 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 113 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 114 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 115 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 116 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 117 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 118 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup11Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 119 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup11_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 11 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup11Block0_checked
  · exact sixTurnExtensionGroup11Block1_checked
  · exact sixTurnExtensionGroup11Block2_checked
  · exact sixTurnExtensionGroup11Block3_checked
  · exact sixTurnExtensionGroup11Block4_checked
  · exact sixTurnExtensionGroup11Block5_checked
  · exact sixTurnExtensionGroup11Block6_checked
  · exact sixTurnExtensionGroup11Block7_checked
  · exact sixTurnExtensionGroup11Block8_checked
  · exact sixTurnExtensionGroup11Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
