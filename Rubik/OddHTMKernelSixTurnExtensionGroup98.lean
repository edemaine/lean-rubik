module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup98Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 980 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 981 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 982 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 983 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 984 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 985 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 986 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 987 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 988 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup98Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 989 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup98_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 98 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup98Block0_checked
  · exact sixTurnExtensionGroup98Block1_checked
  · exact sixTurnExtensionGroup98Block2_checked
  · exact sixTurnExtensionGroup98Block3_checked
  · exact sixTurnExtensionGroup98Block4_checked
  · exact sixTurnExtensionGroup98Block5_checked
  · exact sixTurnExtensionGroup98Block6_checked
  · exact sixTurnExtensionGroup98Block7_checked
  · exact sixTurnExtensionGroup98Block8_checked
  · exact sixTurnExtensionGroup98Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
