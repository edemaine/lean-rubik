module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup45Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 450 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 451 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 452 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 453 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 454 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 455 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 456 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 457 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 458 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup45Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 459 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup45_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 45 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup45Block0_checked
  · exact sixTurnExtensionGroup45Block1_checked
  · exact sixTurnExtensionGroup45Block2_checked
  · exact sixTurnExtensionGroup45Block3_checked
  · exact sixTurnExtensionGroup45Block4_checked
  · exact sixTurnExtensionGroup45Block5_checked
  · exact sixTurnExtensionGroup45Block6_checked
  · exact sixTurnExtensionGroup45Block7_checked
  · exact sixTurnExtensionGroup45Block8_checked
  · exact sixTurnExtensionGroup45Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
