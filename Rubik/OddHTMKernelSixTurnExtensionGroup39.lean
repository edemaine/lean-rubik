module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup39Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 390 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 391 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 392 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 393 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 394 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 395 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 396 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 397 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 398 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup39Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 399 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup39_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 39 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup39Block0_checked
  · exact sixTurnExtensionGroup39Block1_checked
  · exact sixTurnExtensionGroup39Block2_checked
  · exact sixTurnExtensionGroup39Block3_checked
  · exact sixTurnExtensionGroup39Block4_checked
  · exact sixTurnExtensionGroup39Block5_checked
  · exact sixTurnExtensionGroup39Block6_checked
  · exact sixTurnExtensionGroup39Block7_checked
  · exact sixTurnExtensionGroup39Block8_checked
  · exact sixTurnExtensionGroup39Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
