module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup84Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 840 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 841 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 842 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 843 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 844 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 845 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 846 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 847 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 848 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup84Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 849 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup84_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 84 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup84Block0_checked
  · exact sixTurnExtensionGroup84Block1_checked
  · exact sixTurnExtensionGroup84Block2_checked
  · exact sixTurnExtensionGroup84Block3_checked
  · exact sixTurnExtensionGroup84Block4_checked
  · exact sixTurnExtensionGroup84Block5_checked
  · exact sixTurnExtensionGroup84Block6_checked
  · exact sixTurnExtensionGroup84Block7_checked
  · exact sixTurnExtensionGroup84Block8_checked
  · exact sixTurnExtensionGroup84Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
