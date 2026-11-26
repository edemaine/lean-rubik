module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup4Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 40 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 41 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 42 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 43 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 44 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 45 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 46 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 47 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 48 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup4Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 49 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup4_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 4 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup4Block0_checked
  · exact sixTurnExtensionGroup4Block1_checked
  · exact sixTurnExtensionGroup4Block2_checked
  · exact sixTurnExtensionGroup4Block3_checked
  · exact sixTurnExtensionGroup4Block4_checked
  · exact sixTurnExtensionGroup4Block5_checked
  · exact sixTurnExtensionGroup4Block6_checked
  · exact sixTurnExtensionGroup4Block7_checked
  · exact sixTurnExtensionGroup4Block8_checked
  · exact sixTurnExtensionGroup4Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
