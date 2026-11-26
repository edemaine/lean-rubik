module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup95Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 950 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 951 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 952 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 953 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 954 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 955 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 956 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 957 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 958 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup95Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 959 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup95_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 95 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup95Block0_checked
  · exact sixTurnExtensionGroup95Block1_checked
  · exact sixTurnExtensionGroup95Block2_checked
  · exact sixTurnExtensionGroup95Block3_checked
  · exact sixTurnExtensionGroup95Block4_checked
  · exact sixTurnExtensionGroup95Block5_checked
  · exact sixTurnExtensionGroup95Block6_checked
  · exact sixTurnExtensionGroup95Block7_checked
  · exact sixTurnExtensionGroup95Block8_checked
  · exact sixTurnExtensionGroup95Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
