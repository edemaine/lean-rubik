module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup15Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 150 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 151 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 152 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 153 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 154 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 155 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 156 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 157 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 158 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup15Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 159 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup15_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 15 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup15Block0_checked
  · exact sixTurnExtensionGroup15Block1_checked
  · exact sixTurnExtensionGroup15Block2_checked
  · exact sixTurnExtensionGroup15Block3_checked
  · exact sixTurnExtensionGroup15Block4_checked
  · exact sixTurnExtensionGroup15Block5_checked
  · exact sixTurnExtensionGroup15Block6_checked
  · exact sixTurnExtensionGroup15Block7_checked
  · exact sixTurnExtensionGroup15Block8_checked
  · exact sixTurnExtensionGroup15Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
