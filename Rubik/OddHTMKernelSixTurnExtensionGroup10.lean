module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup10Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 100 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 101 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 102 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 103 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 104 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 105 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 106 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 107 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 108 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup10Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 109 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup10_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 10 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup10Block0_checked
  · exact sixTurnExtensionGroup10Block1_checked
  · exact sixTurnExtensionGroup10Block2_checked
  · exact sixTurnExtensionGroup10Block3_checked
  · exact sixTurnExtensionGroup10Block4_checked
  · exact sixTurnExtensionGroup10Block5_checked
  · exact sixTurnExtensionGroup10Block6_checked
  · exact sixTurnExtensionGroup10Block7_checked
  · exact sixTurnExtensionGroup10Block8_checked
  · exact sixTurnExtensionGroup10Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
