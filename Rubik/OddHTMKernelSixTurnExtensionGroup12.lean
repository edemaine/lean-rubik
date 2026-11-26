module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup12Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 120 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 121 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 122 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 123 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 124 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 125 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 126 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 127 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 128 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup12Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 129 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup12_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 12 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup12Block0_checked
  · exact sixTurnExtensionGroup12Block1_checked
  · exact sixTurnExtensionGroup12Block2_checked
  · exact sixTurnExtensionGroup12Block3_checked
  · exact sixTurnExtensionGroup12Block4_checked
  · exact sixTurnExtensionGroup12Block5_checked
  · exact sixTurnExtensionGroup12Block6_checked
  · exact sixTurnExtensionGroup12Block7_checked
  · exact sixTurnExtensionGroup12Block8_checked
  · exact sixTurnExtensionGroup12Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
