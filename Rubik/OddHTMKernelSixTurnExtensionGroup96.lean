module

public import Rubik.OddHTMKernelFastPhaseMove
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup96Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 960 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 961 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 962 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 963 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 964 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 965 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 966 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 967 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 968 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

private theorem sixTurnExtensionGroup96Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 969 = true := by
  exact checkFastSixTurnExtensionSlice_sound (by decide +kernel)

theorem sixTurnExtensionGroup96_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 96 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup96Block0_checked
  · exact sixTurnExtensionGroup96Block1_checked
  · exact sixTurnExtensionGroup96Block2_checked
  · exact sixTurnExtensionGroup96Block3_checked
  · exact sixTurnExtensionGroup96Block4_checked
  · exact sixTurnExtensionGroup96Block5_checked
  · exact sixTurnExtensionGroup96Block6_checked
  · exact sixTurnExtensionGroup96Block7_checked
  · exact sixTurnExtensionGroup96Block8_checked
  · exact sixTurnExtensionGroup96Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
