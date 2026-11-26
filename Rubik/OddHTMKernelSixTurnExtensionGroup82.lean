module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup82Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 820 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 821 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 822 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 823 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 824 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 825 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 826 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 827 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 828 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup82Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 829 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup82_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 82 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup82Block0_checked
  · exact sixTurnExtensionGroup82Block1_checked
  · exact sixTurnExtensionGroup82Block2_checked
  · exact sixTurnExtensionGroup82Block3_checked
  · exact sixTurnExtensionGroup82Block4_checked
  · exact sixTurnExtensionGroup82Block5_checked
  · exact sixTurnExtensionGroup82Block6_checked
  · exact sixTurnExtensionGroup82Block7_checked
  · exact sixTurnExtensionGroup82Block8_checked
  · exact sixTurnExtensionGroup82Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
