module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup88Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 880 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 881 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 882 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 883 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 884 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 885 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 886 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 887 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 888 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup88Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 889 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup88_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 88 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup88Block0_checked
  · exact sixTurnExtensionGroup88Block1_checked
  · exact sixTurnExtensionGroup88Block2_checked
  · exact sixTurnExtensionGroup88Block3_checked
  · exact sixTurnExtensionGroup88Block4_checked
  · exact sixTurnExtensionGroup88Block5_checked
  · exact sixTurnExtensionGroup88Block6_checked
  · exact sixTurnExtensionGroup88Block7_checked
  · exact sixTurnExtensionGroup88Block8_checked
  · exact sixTurnExtensionGroup88Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
