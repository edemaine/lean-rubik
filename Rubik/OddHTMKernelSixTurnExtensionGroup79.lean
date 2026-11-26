module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup79Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 790 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 791 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 792 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 793 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 794 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 795 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 796 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 797 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 798 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup79Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 799 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup79_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 79 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup79Block0_checked
  · exact sixTurnExtensionGroup79Block1_checked
  · exact sixTurnExtensionGroup79Block2_checked
  · exact sixTurnExtensionGroup79Block3_checked
  · exact sixTurnExtensionGroup79Block4_checked
  · exact sixTurnExtensionGroup79Block5_checked
  · exact sixTurnExtensionGroup79Block6_checked
  · exact sixTurnExtensionGroup79Block7_checked
  · exact sixTurnExtensionGroup79Block8_checked
  · exact sixTurnExtensionGroup79Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
