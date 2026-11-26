module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup52Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 520 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 521 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 522 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 523 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 524 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 525 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 526 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 527 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 528 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup52Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 529 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup52_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 52 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup52Block0_checked
  · exact sixTurnExtensionGroup52Block1_checked
  · exact sixTurnExtensionGroup52Block2_checked
  · exact sixTurnExtensionGroup52Block3_checked
  · exact sixTurnExtensionGroup52Block4_checked
  · exact sixTurnExtensionGroup52Block5_checked
  · exact sixTurnExtensionGroup52Block6_checked
  · exact sixTurnExtensionGroup52Block7_checked
  · exact sixTurnExtensionGroup52Block8_checked
  · exact sixTurnExtensionGroup52Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
