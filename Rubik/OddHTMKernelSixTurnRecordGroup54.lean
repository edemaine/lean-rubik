module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup54Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 432 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 433 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 434 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 435 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 436 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 437 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 438 = true := by
  decide +kernel

private theorem sixTurnRecordGroup54Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 439 = true := by
  decide +kernel

theorem sixTurnRecordGroup54_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 54 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup54Block0_checked
  · exact sixTurnRecordGroup54Block1_checked
  · exact sixTurnRecordGroup54Block2_checked
  · exact sixTurnRecordGroup54Block3_checked
  · exact sixTurnRecordGroup54Block4_checked
  · exact sixTurnRecordGroup54Block5_checked
  · exact sixTurnRecordGroup54Block6_checked
  · exact sixTurnRecordGroup54Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
