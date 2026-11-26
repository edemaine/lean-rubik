module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup86Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 860 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 861 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 862 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 863 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 864 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 865 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 866 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 867 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 868 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup86Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 869 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup86_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 86 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup86Block0_checked
  · exact sixTurnExtensionGroup86Block1_checked
  · exact sixTurnExtensionGroup86Block2_checked
  · exact sixTurnExtensionGroup86Block3_checked
  · exact sixTurnExtensionGroup86Block4_checked
  · exact sixTurnExtensionGroup86Block5_checked
  · exact sixTurnExtensionGroup86Block6_checked
  · exact sixTurnExtensionGroup86Block7_checked
  · exact sixTurnExtensionGroup86Block8_checked
  · exact sixTurnExtensionGroup86Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
