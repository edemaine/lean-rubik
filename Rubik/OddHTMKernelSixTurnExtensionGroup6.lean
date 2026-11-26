module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup6Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 60 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 61 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 62 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 63 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 64 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 65 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 66 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 67 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 68 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup6Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 69 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup6_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 6 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup6Block0_checked
  · exact sixTurnExtensionGroup6Block1_checked
  · exact sixTurnExtensionGroup6Block2_checked
  · exact sixTurnExtensionGroup6Block3_checked
  · exact sixTurnExtensionGroup6Block4_checked
  · exact sixTurnExtensionGroup6Block5_checked
  · exact sixTurnExtensionGroup6Block6_checked
  · exact sixTurnExtensionGroup6Block7_checked
  · exact sixTurnExtensionGroup6Block8_checked
  · exact sixTurnExtensionGroup6Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
