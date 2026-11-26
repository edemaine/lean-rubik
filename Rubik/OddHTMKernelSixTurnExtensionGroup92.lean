module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup92Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 920 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 921 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 922 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 923 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 924 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 925 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 926 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 927 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 928 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup92Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 929 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup92_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 92 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup92Block0_checked
  · exact sixTurnExtensionGroup92Block1_checked
  · exact sixTurnExtensionGroup92Block2_checked
  · exact sixTurnExtensionGroup92Block3_checked
  · exact sixTurnExtensionGroup92Block4_checked
  · exact sixTurnExtensionGroup92Block5_checked
  · exact sixTurnExtensionGroup92Block6_checked
  · exact sixTurnExtensionGroup92Block7_checked
  · exact sixTurnExtensionGroup92Block8_checked
  · exact sixTurnExtensionGroup92Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
