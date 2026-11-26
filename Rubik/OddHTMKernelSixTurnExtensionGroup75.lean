module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup75Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 750 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 751 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 752 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 753 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 754 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 755 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 756 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 757 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 758 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup75Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 759 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup75_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 75 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup75Block0_checked
  · exact sixTurnExtensionGroup75Block1_checked
  · exact sixTurnExtensionGroup75Block2_checked
  · exact sixTurnExtensionGroup75Block3_checked
  · exact sixTurnExtensionGroup75Block4_checked
  · exact sixTurnExtensionGroup75Block5_checked
  · exact sixTurnExtensionGroup75Block6_checked
  · exact sixTurnExtensionGroup75Block7_checked
  · exact sixTurnExtensionGroup75Block8_checked
  · exact sixTurnExtensionGroup75Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
