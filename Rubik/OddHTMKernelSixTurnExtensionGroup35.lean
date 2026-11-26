module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup35Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 350 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 351 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 352 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 353 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 354 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 355 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 356 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 357 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 358 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup35Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 359 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup35_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 35 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup35Block0_checked
  · exact sixTurnExtensionGroup35Block1_checked
  · exact sixTurnExtensionGroup35Block2_checked
  · exact sixTurnExtensionGroup35Block3_checked
  · exact sixTurnExtensionGroup35Block4_checked
  · exact sixTurnExtensionGroup35Block5_checked
  · exact sixTurnExtensionGroup35Block6_checked
  · exact sixTurnExtensionGroup35Block7_checked
  · exact sixTurnExtensionGroup35Block8_checked
  · exact sixTurnExtensionGroup35Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
