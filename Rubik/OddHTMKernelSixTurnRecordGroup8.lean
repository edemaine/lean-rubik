module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup8Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 64 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 65 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 66 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 67 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 68 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 69 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 70 = true := by
  decide +kernel

private theorem sixTurnRecordGroup8Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 71 = true := by
  decide +kernel

theorem sixTurnRecordGroup8_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 8 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup8Block0_checked
  · exact sixTurnRecordGroup8Block1_checked
  · exact sixTurnRecordGroup8Block2_checked
  · exact sixTurnRecordGroup8Block3_checked
  · exact sixTurnRecordGroup8Block4_checked
  · exact sixTurnRecordGroup8Block5_checked
  · exact sixTurnRecordGroup8Block6_checked
  · exact sixTurnRecordGroup8Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
