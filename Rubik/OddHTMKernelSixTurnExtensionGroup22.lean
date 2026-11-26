module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup22Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 220 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 221 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 222 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 223 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 224 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 225 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 226 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 227 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 228 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup22Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 229 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup22_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 22 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup22Block0_checked
  · exact sixTurnExtensionGroup22Block1_checked
  · exact sixTurnExtensionGroup22Block2_checked
  · exact sixTurnExtensionGroup22Block3_checked
  · exact sixTurnExtensionGroup22Block4_checked
  · exact sixTurnExtensionGroup22Block5_checked
  · exact sixTurnExtensionGroup22Block6_checked
  · exact sixTurnExtensionGroup22Block7_checked
  · exact sixTurnExtensionGroup22Block8_checked
  · exact sixTurnExtensionGroup22Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
