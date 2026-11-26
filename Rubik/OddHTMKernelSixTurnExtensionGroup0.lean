module

public import Rubik.OddHTMKernelSixTurnExtensionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnExtensionGroup0Block0_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 0 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block1_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 1 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block2_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 2 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block3_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 3 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block4_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 4 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block5_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 5 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block6_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 6 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block7_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 7 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block8_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 8 = true := by
  decide +kernel

private theorem sixTurnExtensionGroup0Block9_checked :
    checkFinSlice checkSixTurnExtensionRowAll 6 9 = true := by
  decide +kernel

theorem sixTurnExtensionGroup0_checked (slice : Fin 10) :
    checkFinSlice checkSixTurnExtensionRowAll 6 (10 * 0 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnExtensionGroup0Block0_checked
  · exact sixTurnExtensionGroup0Block1_checked
  · exact sixTurnExtensionGroup0Block2_checked
  · exact sixTurnExtensionGroup0Block3_checked
  · exact sixTurnExtensionGroup0Block4_checked
  · exact sixTurnExtensionGroup0Block5_checked
  · exact sixTurnExtensionGroup0Block6_checked
  · exact sixTurnExtensionGroup0Block7_checked
  · exact sixTurnExtensionGroup0Block8_checked
  · exact sixTurnExtensionGroup0Block9_checked

end Rubik.Cube.Odd.HTM.KernelCover
