module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup7Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 70 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 71 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 72 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 73 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 74 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 75 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 76 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 77 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 78 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup7Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 79 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup7_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 7 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup7Block0_checked
  · exact sixTurnExtensionGroup7Block1_checked
  · exact sixTurnExtensionGroup7Block2_checked
  · exact sixTurnExtensionGroup7Block3_checked
  · exact sixTurnExtensionGroup7Block4_checked
  · exact sixTurnExtensionGroup7Block5_checked
  · exact sixTurnExtensionGroup7Block6_checked
  · exact sixTurnExtensionGroup7Block7_checked
  · exact sixTurnExtensionGroup7Block8_checked
  · exact sixTurnExtensionGroup7Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
