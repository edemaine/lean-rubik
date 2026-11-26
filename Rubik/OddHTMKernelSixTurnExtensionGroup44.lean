module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup44Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 440 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 441 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 442 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 443 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 444 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 445 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 446 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 447 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 448 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup44Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 449 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup44_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 44 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup44Block0_checked
  · exact sixTurnExtensionGroup44Block1_checked
  · exact sixTurnExtensionGroup44Block2_checked
  · exact sixTurnExtensionGroup44Block3_checked
  · exact sixTurnExtensionGroup44Block4_checked
  · exact sixTurnExtensionGroup44Block5_checked
  · exact sixTurnExtensionGroup44Block6_checked
  · exact sixTurnExtensionGroup44Block7_checked
  · exact sixTurnExtensionGroup44Block8_checked
  · exact sixTurnExtensionGroup44Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
