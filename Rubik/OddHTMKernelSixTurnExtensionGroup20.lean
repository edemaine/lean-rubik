module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup20Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 200 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 201 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 202 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 203 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 204 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 205 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 206 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 207 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 208 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup20Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 209 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup20_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 20 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup20Block0_checked
  · exact sixTurnExtensionGroup20Block1_checked
  · exact sixTurnExtensionGroup20Block2_checked
  · exact sixTurnExtensionGroup20Block3_checked
  · exact sixTurnExtensionGroup20Block4_checked
  · exact sixTurnExtensionGroup20Block5_checked
  · exact sixTurnExtensionGroup20Block6_checked
  · exact sixTurnExtensionGroup20Block7_checked
  · exact sixTurnExtensionGroup20Block8_checked
  · exact sixTurnExtensionGroup20Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
