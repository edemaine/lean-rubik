module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup91Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 910 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 911 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 912 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 913 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 914 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 915 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 916 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 917 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 918 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup91Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 919 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup91_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 91 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup91Block0_checked
  · exact sixTurnExtensionGroup91Block1_checked
  · exact sixTurnExtensionGroup91Block2_checked
  · exact sixTurnExtensionGroup91Block3_checked
  · exact sixTurnExtensionGroup91Block4_checked
  · exact sixTurnExtensionGroup91Block5_checked
  · exact sixTurnExtensionGroup91Block6_checked
  · exact sixTurnExtensionGroup91Block7_checked
  · exact sixTurnExtensionGroup91Block8_checked
  · exact sixTurnExtensionGroup91Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
