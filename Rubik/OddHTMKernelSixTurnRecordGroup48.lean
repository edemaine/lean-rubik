module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup48Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 384 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 385 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 386 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 387 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 388 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 389 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 390 = true := by
  decide +kernel

private theorem sixTurnRecordGroup48Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 391 = true := by
  decide +kernel

theorem sixTurnRecordGroup48_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 48 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup48Block0_checked
  · exact sixTurnRecordGroup48Block1_checked
  · exact sixTurnRecordGroup48Block2_checked
  · exact sixTurnRecordGroup48Block3_checked
  · exact sixTurnRecordGroup48Block4_checked
  · exact sixTurnRecordGroup48Block5_checked
  · exact sixTurnRecordGroup48Block6_checked
  · exact sixTurnRecordGroup48Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
