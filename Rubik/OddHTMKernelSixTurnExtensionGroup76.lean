module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup76Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 760 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 761 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 762 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 763 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 764 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 765 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 766 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 767 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 768 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup76Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 769 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup76_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 76 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup76Block0_checked
  · exact sixTurnExtensionGroup76Block1_checked
  · exact sixTurnExtensionGroup76Block2_checked
  · exact sixTurnExtensionGroup76Block3_checked
  · exact sixTurnExtensionGroup76Block4_checked
  · exact sixTurnExtensionGroup76Block5_checked
  · exact sixTurnExtensionGroup76Block6_checked
  · exact sixTurnExtensionGroup76Block7_checked
  · exact sixTurnExtensionGroup76Block8_checked
  · exact sixTurnExtensionGroup76Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
