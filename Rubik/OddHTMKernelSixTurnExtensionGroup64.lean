module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup64Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 640 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 641 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 642 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 643 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 644 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 645 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 646 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 647 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 648 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup64Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 649 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup64_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 64 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup64Block0_checked
  · exact sixTurnExtensionGroup64Block1_checked
  · exact sixTurnExtensionGroup64Block2_checked
  · exact sixTurnExtensionGroup64Block3_checked
  · exact sixTurnExtensionGroup64Block4_checked
  · exact sixTurnExtensionGroup64Block5_checked
  · exact sixTurnExtensionGroup64Block6_checked
  · exact sixTurnExtensionGroup64Block7_checked
  · exact sixTurnExtensionGroup64Block8_checked
  · exact sixTurnExtensionGroup64Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
