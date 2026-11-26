module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup33Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 330 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 331 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 332 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 333 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 334 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 335 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 336 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 337 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 338 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup33Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 339 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup33_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 33 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup33Block0_checked
  · exact sixTurnExtensionGroup33Block1_checked
  · exact sixTurnExtensionGroup33Block2_checked
  · exact sixTurnExtensionGroup33Block3_checked
  · exact sixTurnExtensionGroup33Block4_checked
  · exact sixTurnExtensionGroup33Block5_checked
  · exact sixTurnExtensionGroup33Block6_checked
  · exact sixTurnExtensionGroup33Block7_checked
  · exact sixTurnExtensionGroup33Block8_checked
  · exact sixTurnExtensionGroup33Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
