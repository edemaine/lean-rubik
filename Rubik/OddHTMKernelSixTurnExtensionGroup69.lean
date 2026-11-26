module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup69Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 690 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 691 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 692 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 693 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 694 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 695 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 696 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 697 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 698 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup69Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 699 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup69_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 69 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup69Block0_checked
  · exact sixTurnExtensionGroup69Block1_checked
  · exact sixTurnExtensionGroup69Block2_checked
  · exact sixTurnExtensionGroup69Block3_checked
  · exact sixTurnExtensionGroup69Block4_checked
  · exact sixTurnExtensionGroup69Block5_checked
  · exact sixTurnExtensionGroup69Block6_checked
  · exact sixTurnExtensionGroup69Block7_checked
  · exact sixTurnExtensionGroup69Block8_checked
  · exact sixTurnExtensionGroup69Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
