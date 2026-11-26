module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup97Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 970 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 971 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 972 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 973 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 974 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 975 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 976 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 977 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 978 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup97Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 979 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup97_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 97 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup97Block0_checked
  · exact sixTurnExtensionGroup97Block1_checked
  · exact sixTurnExtensionGroup97Block2_checked
  · exact sixTurnExtensionGroup97Block3_checked
  · exact sixTurnExtensionGroup97Block4_checked
  · exact sixTurnExtensionGroup97Block5_checked
  · exact sixTurnExtensionGroup97Block6_checked
  · exact sixTurnExtensionGroup97Block7_checked
  · exact sixTurnExtensionGroup97Block8_checked
  · exact sixTurnExtensionGroup97Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
