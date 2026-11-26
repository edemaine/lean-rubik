module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup85Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 850 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 851 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 852 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 853 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 854 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 855 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 856 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 857 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 858 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup85Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 859 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup85_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 85 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup85Block0_checked
  · exact sixTurnExtensionGroup85Block1_checked
  · exact sixTurnExtensionGroup85Block2_checked
  · exact sixTurnExtensionGroup85Block3_checked
  · exact sixTurnExtensionGroup85Block4_checked
  · exact sixTurnExtensionGroup85Block5_checked
  · exact sixTurnExtensionGroup85Block6_checked
  · exact sixTurnExtensionGroup85Block7_checked
  · exact sixTurnExtensionGroup85Block8_checked
  · exact sixTurnExtensionGroup85Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
