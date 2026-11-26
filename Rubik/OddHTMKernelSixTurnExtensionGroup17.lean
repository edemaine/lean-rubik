module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup17Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 170 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 171 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 172 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 173 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 174 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 175 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 176 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 177 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 178 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup17Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 179 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup17_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 17 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup17Block0_checked
  · exact sixTurnExtensionGroup17Block1_checked
  · exact sixTurnExtensionGroup17Block2_checked
  · exact sixTurnExtensionGroup17Block3_checked
  · exact sixTurnExtensionGroup17Block4_checked
  · exact sixTurnExtensionGroup17Block5_checked
  · exact sixTurnExtensionGroup17Block6_checked
  · exact sixTurnExtensionGroup17Block7_checked
  · exact sixTurnExtensionGroup17Block8_checked
  · exact sixTurnExtensionGroup17Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
