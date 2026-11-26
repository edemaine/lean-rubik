module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup51Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 510 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 511 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 512 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 513 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 514 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 515 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 516 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 517 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 518 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup51Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 519 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup51_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 51 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup51Block0_checked
  · exact sixTurnExtensionGroup51Block1_checked
  · exact sixTurnExtensionGroup51Block2_checked
  · exact sixTurnExtensionGroup51Block3_checked
  · exact sixTurnExtensionGroup51Block4_checked
  · exact sixTurnExtensionGroup51Block5_checked
  · exact sixTurnExtensionGroup51Block6_checked
  · exact sixTurnExtensionGroup51Block7_checked
  · exact sixTurnExtensionGroup51Block8_checked
  · exact sixTurnExtensionGroup51Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
