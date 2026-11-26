module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup63Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 504 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 505 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 506 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 507 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 508 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 509 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 510 = true := by
  decide +kernel

private theorem sixTurnRecordGroup63Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 511 = true := by
  decide +kernel

theorem sixTurnRecordGroup63_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 63 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup63Block0_checked
  · exact sixTurnRecordGroup63Block1_checked
  · exact sixTurnRecordGroup63Block2_checked
  · exact sixTurnRecordGroup63Block3_checked
  · exact sixTurnRecordGroup63Block4_checked
  · exact sixTurnRecordGroup63Block5_checked
  · exact sixTurnRecordGroup63Block6_checked
  · exact sixTurnRecordGroup63Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
