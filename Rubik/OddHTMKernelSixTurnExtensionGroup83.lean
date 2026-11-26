module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup83Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 830 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 831 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 832 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 833 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 834 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 835 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 836 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 837 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 838 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup83Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 839 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup83_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 83 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup83Block0_checked
  · exact sixTurnExtensionGroup83Block1_checked
  · exact sixTurnExtensionGroup83Block2_checked
  · exact sixTurnExtensionGroup83Block3_checked
  · exact sixTurnExtensionGroup83Block4_checked
  · exact sixTurnExtensionGroup83Block5_checked
  · exact sixTurnExtensionGroup83Block6_checked
  · exact sixTurnExtensionGroup83Block7_checked
  · exact sixTurnExtensionGroup83Block8_checked
  · exact sixTurnExtensionGroup83Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
