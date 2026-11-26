module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup18Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 180 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 181 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 182 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 183 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 184 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 185 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 186 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 187 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 188 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup18Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 189 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup18_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 18 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup18Block0_checked
  · exact sixTurnExtensionGroup18Block1_checked
  · exact sixTurnExtensionGroup18Block2_checked
  · exact sixTurnExtensionGroup18Block3_checked
  · exact sixTurnExtensionGroup18Block4_checked
  · exact sixTurnExtensionGroup18Block5_checked
  · exact sixTurnExtensionGroup18Block6_checked
  · exact sixTurnExtensionGroup18Block7_checked
  · exact sixTurnExtensionGroup18Block8_checked
  · exact sixTurnExtensionGroup18Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
