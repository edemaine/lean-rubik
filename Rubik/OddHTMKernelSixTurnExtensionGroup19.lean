module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup19Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 190 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 191 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 192 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 193 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 194 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 195 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 196 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 197 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 198 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup19Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 199 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup19_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 19 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup19Block0_checked
  · exact sixTurnExtensionGroup19Block1_checked
  · exact sixTurnExtensionGroup19Block2_checked
  · exact sixTurnExtensionGroup19Block3_checked
  · exact sixTurnExtensionGroup19Block4_checked
  · exact sixTurnExtensionGroup19Block5_checked
  · exact sixTurnExtensionGroup19Block6_checked
  · exact sixTurnExtensionGroup19Block7_checked
  · exact sixTurnExtensionGroup19Block8_checked
  · exact sixTurnExtensionGroup19Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
