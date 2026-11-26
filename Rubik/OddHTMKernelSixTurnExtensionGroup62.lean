module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup62Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 620 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 621 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 622 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 623 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 624 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 625 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 626 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 627 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 628 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup62Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 629 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup62_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 62 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup62Block0_checked
  · exact sixTurnExtensionGroup62Block1_checked
  · exact sixTurnExtensionGroup62Block2_checked
  · exact sixTurnExtensionGroup62Block3_checked
  · exact sixTurnExtensionGroup62Block4_checked
  · exact sixTurnExtensionGroup62Block5_checked
  · exact sixTurnExtensionGroup62Block6_checked
  · exact sixTurnExtensionGroup62Block7_checked
  · exact sixTurnExtensionGroup62Block8_checked
  · exact sixTurnExtensionGroup62Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
