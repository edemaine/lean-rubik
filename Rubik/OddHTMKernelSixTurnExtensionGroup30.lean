module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup30Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 300 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 301 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 302 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 303 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 304 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 305 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 306 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 307 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 308 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup30Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 309 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup30_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 30 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup30Block0_checked
  · exact sixTurnExtensionGroup30Block1_checked
  · exact sixTurnExtensionGroup30Block2_checked
  · exact sixTurnExtensionGroup30Block3_checked
  · exact sixTurnExtensionGroup30Block4_checked
  · exact sixTurnExtensionGroup30Block5_checked
  · exact sixTurnExtensionGroup30Block6_checked
  · exact sixTurnExtensionGroup30Block7_checked
  · exact sixTurnExtensionGroup30Block8_checked
  · exact sixTurnExtensionGroup30Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
