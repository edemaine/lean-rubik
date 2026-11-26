module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup24Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 240 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 241 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 242 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 243 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 244 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 245 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 246 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 247 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 248 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup24Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 249 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup24_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 24 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup24Block0_checked
  · exact sixTurnExtensionGroup24Block1_checked
  · exact sixTurnExtensionGroup24Block2_checked
  · exact sixTurnExtensionGroup24Block3_checked
  · exact sixTurnExtensionGroup24Block4_checked
  · exact sixTurnExtensionGroup24Block5_checked
  · exact sixTurnExtensionGroup24Block6_checked
  · exact sixTurnExtensionGroup24Block7_checked
  · exact sixTurnExtensionGroup24Block8_checked
  · exact sixTurnExtensionGroup24Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
