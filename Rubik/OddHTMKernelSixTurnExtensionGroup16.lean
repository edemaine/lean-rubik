module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup16Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 160 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 161 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 162 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 163 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 164 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 165 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 166 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 167 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 168 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup16Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 169 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup16_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 16 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup16Block0_checked
  · exact sixTurnExtensionGroup16Block1_checked
  · exact sixTurnExtensionGroup16Block2_checked
  · exact sixTurnExtensionGroup16Block3_checked
  · exact sixTurnExtensionGroup16Block4_checked
  · exact sixTurnExtensionGroup16Block5_checked
  · exact sixTurnExtensionGroup16Block6_checked
  · exact sixTurnExtensionGroup16Block7_checked
  · exact sixTurnExtensionGroup16Block8_checked
  · exact sixTurnExtensionGroup16Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
