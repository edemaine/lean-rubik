module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup65Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 520 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 521 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 522 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 523 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 524 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 525 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 526 = true := by
  decide +kernel

private theorem sixTurnRecordGroup65Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 527 = true := by
  decide +kernel

theorem sixTurnRecordGroup65_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 65 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup65Block0_checked
  · exact sixTurnRecordGroup65Block1_checked
  · exact sixTurnRecordGroup65Block2_checked
  · exact sixTurnRecordGroup65Block3_checked
  · exact sixTurnRecordGroup65Block4_checked
  · exact sixTurnRecordGroup65Block5_checked
  · exact sixTurnRecordGroup65Block6_checked
  · exact sixTurnRecordGroup65Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
