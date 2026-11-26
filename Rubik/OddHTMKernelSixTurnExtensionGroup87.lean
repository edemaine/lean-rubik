module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup87Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 870 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 871 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 872 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 873 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 874 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 875 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 876 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 877 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 878 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup87Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 879 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup87_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 87 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup87Block0_checked
  · exact sixTurnExtensionGroup87Block1_checked
  · exact sixTurnExtensionGroup87Block2_checked
  · exact sixTurnExtensionGroup87Block3_checked
  · exact sixTurnExtensionGroup87Block4_checked
  · exact sixTurnExtensionGroup87Block5_checked
  · exact sixTurnExtensionGroup87Block6_checked
  · exact sixTurnExtensionGroup87Block7_checked
  · exact sixTurnExtensionGroup87Block8_checked
  · exact sixTurnExtensionGroup87Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
