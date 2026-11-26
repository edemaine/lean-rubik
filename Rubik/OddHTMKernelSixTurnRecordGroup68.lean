module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup68Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 544 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 545 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 546 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 547 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 548 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 549 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 550 = true := by
  decide +kernel

private theorem sixTurnRecordGroup68Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 551 = true := by
  decide +kernel

theorem sixTurnRecordGroup68_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 68 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup68Block0_checked
  · exact sixTurnRecordGroup68Block1_checked
  · exact sixTurnRecordGroup68Block2_checked
  · exact sixTurnRecordGroup68Block3_checked
  · exact sixTurnRecordGroup68Block4_checked
  · exact sixTurnRecordGroup68Block5_checked
  · exact sixTurnRecordGroup68Block6_checked
  · exact sixTurnRecordGroup68Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
