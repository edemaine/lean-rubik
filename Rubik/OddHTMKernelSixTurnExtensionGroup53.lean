module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup53Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 530 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 531 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 532 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 533 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 534 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 535 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 536 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 537 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 538 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup53Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 539 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup53_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 53 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup53Block0_checked
  · exact sixTurnExtensionGroup53Block1_checked
  · exact sixTurnExtensionGroup53Block2_checked
  · exact sixTurnExtensionGroup53Block3_checked
  · exact sixTurnExtensionGroup53Block4_checked
  · exact sixTurnExtensionGroup53Block5_checked
  · exact sixTurnExtensionGroup53Block6_checked
  · exact sixTurnExtensionGroup53Block7_checked
  · exact sixTurnExtensionGroup53Block8_checked
  · exact sixTurnExtensionGroup53Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
