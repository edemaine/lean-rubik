module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup74Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 592 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 593 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 594 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 595 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 596 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 597 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 598 = true := by
  decide +kernel

private theorem sixTurnRecordGroup74Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 599 = true := by
  decide +kernel

theorem sixTurnRecordGroup74_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 74 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup74Block0_checked
  · exact sixTurnRecordGroup74Block1_checked
  · exact sixTurnRecordGroup74Block2_checked
  · exact sixTurnRecordGroup74Block3_checked
  · exact sixTurnRecordGroup74Block4_checked
  · exact sixTurnRecordGroup74Block5_checked
  · exact sixTurnRecordGroup74Block6_checked
  · exact sixTurnRecordGroup74Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
