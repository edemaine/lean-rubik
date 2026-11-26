module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup14Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 140 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 141 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 142 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 143 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 144 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 145 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 146 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 147 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 148 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup14Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 149 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup14_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 14 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup14Block0_checked
  · exact sixTurnExtensionGroup14Block1_checked
  · exact sixTurnExtensionGroup14Block2_checked
  · exact sixTurnExtensionGroup14Block3_checked
  · exact sixTurnExtensionGroup14Block4_checked
  · exact sixTurnExtensionGroup14Block5_checked
  · exact sixTurnExtensionGroup14Block6_checked
  · exact sixTurnExtensionGroup14Block7_checked
  · exact sixTurnExtensionGroup14Block8_checked
  · exact sixTurnExtensionGroup14Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
