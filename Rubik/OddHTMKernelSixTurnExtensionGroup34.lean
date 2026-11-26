module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup34Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 340 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 341 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 342 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 343 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 344 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 345 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 346 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 347 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 348 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup34Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 349 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup34_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 34 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup34Block0_checked
  · exact sixTurnExtensionGroup34Block1_checked
  · exact sixTurnExtensionGroup34Block2_checked
  · exact sixTurnExtensionGroup34Block3_checked
  · exact sixTurnExtensionGroup34Block4_checked
  · exact sixTurnExtensionGroup34Block5_checked
  · exact sixTurnExtensionGroup34Block6_checked
  · exact sixTurnExtensionGroup34Block7_checked
  · exact sixTurnExtensionGroup34Block8_checked
  · exact sixTurnExtensionGroup34Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
