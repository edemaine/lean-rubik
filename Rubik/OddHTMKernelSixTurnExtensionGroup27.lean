module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup27Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 270 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 271 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 272 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 273 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 274 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 275 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 276 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 277 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 278 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup27Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 279 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup27_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 27 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup27Block0_checked
  · exact sixTurnExtensionGroup27Block1_checked
  · exact sixTurnExtensionGroup27Block2_checked
  · exact sixTurnExtensionGroup27Block3_checked
  · exact sixTurnExtensionGroup27Block4_checked
  · exact sixTurnExtensionGroup27Block5_checked
  · exact sixTurnExtensionGroup27Block6_checked
  · exact sixTurnExtensionGroup27Block7_checked
  · exact sixTurnExtensionGroup27Block8_checked
  · exact sixTurnExtensionGroup27Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
