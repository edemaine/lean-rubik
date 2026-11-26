module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup5Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 50 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 51 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 52 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 53 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 54 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 55 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 56 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 57 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 58 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup5Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 59 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup5_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 5 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup5Block0_checked
  · exact sixTurnExtensionGroup5Block1_checked
  · exact sixTurnExtensionGroup5Block2_checked
  · exact sixTurnExtensionGroup5Block3_checked
  · exact sixTurnExtensionGroup5Block4_checked
  · exact sixTurnExtensionGroup5Block5_checked
  · exact sixTurnExtensionGroup5Block6_checked
  · exact sixTurnExtensionGroup5Block7_checked
  · exact sixTurnExtensionGroup5Block8_checked
  · exact sixTurnExtensionGroup5Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
