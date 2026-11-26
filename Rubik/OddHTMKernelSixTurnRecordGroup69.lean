module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup69Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 552 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 553 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 554 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 555 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 556 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 557 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 558 = true := by
  decide +kernel

private theorem sixTurnRecordGroup69Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 559 = true := by
  decide +kernel

theorem sixTurnRecordGroup69_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 69 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup69Block0_checked
  · exact sixTurnRecordGroup69Block1_checked
  · exact sixTurnRecordGroup69Block2_checked
  · exact sixTurnRecordGroup69Block3_checked
  · exact sixTurnRecordGroup69Block4_checked
  · exact sixTurnRecordGroup69Block5_checked
  · exact sixTurnRecordGroup69Block6_checked
  · exact sixTurnRecordGroup69Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
