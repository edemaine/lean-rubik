module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup67Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 536 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 537 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 538 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 539 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 540 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 541 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 542 = true := by
  decide +kernel

private theorem sixTurnRecordGroup67Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 543 = true := by
  decide +kernel

theorem sixTurnRecordGroup67_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 67 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup67Block0_checked
  · exact sixTurnRecordGroup67Block1_checked
  · exact sixTurnRecordGroup67Block2_checked
  · exact sixTurnRecordGroup67Block3_checked
  · exact sixTurnRecordGroup67Block4_checked
  · exact sixTurnRecordGroup67Block5_checked
  · exact sixTurnRecordGroup67Block6_checked
  · exact sixTurnRecordGroup67Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
