module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup46Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 460 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 461 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 462 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 463 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 464 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 465 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 466 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 467 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 468 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup46Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 469 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup46_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 46 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup46Block0_checked
  · exact sixTurnExtensionGroup46Block1_checked
  · exact sixTurnExtensionGroup46Block2_checked
  · exact sixTurnExtensionGroup46Block3_checked
  · exact sixTurnExtensionGroup46Block4_checked
  · exact sixTurnExtensionGroup46Block5_checked
  · exact sixTurnExtensionGroup46Block6_checked
  · exact sixTurnExtensionGroup46Block7_checked
  · exact sixTurnExtensionGroup46Block8_checked
  · exact sixTurnExtensionGroup46Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
