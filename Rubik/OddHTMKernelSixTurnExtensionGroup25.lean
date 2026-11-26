module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup25Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 250 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 251 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 252 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 253 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 254 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 255 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 256 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 257 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 258 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup25Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 259 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup25_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 25 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup25Block0_checked
  · exact sixTurnExtensionGroup25Block1_checked
  · exact sixTurnExtensionGroup25Block2_checked
  · exact sixTurnExtensionGroup25Block3_checked
  · exact sixTurnExtensionGroup25Block4_checked
  · exact sixTurnExtensionGroup25Block5_checked
  · exact sixTurnExtensionGroup25Block6_checked
  · exact sixTurnExtensionGroup25Block7_checked
  · exact sixTurnExtensionGroup25Block8_checked
  · exact sixTurnExtensionGroup25Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
