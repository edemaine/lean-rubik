module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup99Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 990 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 991 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 992 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 993 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 994 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 995 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 996 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 997 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 998 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup99Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 999 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup99_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 99 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup99Block0_checked
  · exact sixTurnExtensionGroup99Block1_checked
  · exact sixTurnExtensionGroup99Block2_checked
  · exact sixTurnExtensionGroup99Block3_checked
  · exact sixTurnExtensionGroup99Block4_checked
  · exact sixTurnExtensionGroup99Block5_checked
  · exact sixTurnExtensionGroup99Block6_checked
  · exact sixTurnExtensionGroup99Block7_checked
  · exact sixTurnExtensionGroup99Block8_checked
  · exact sixTurnExtensionGroup99Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
