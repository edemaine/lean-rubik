module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup61Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 488 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 489 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 490 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 491 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 492 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 493 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 494 = true := by
  decide +kernel

private theorem sixTurnRecordGroup61Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 495 = true := by
  decide +kernel

theorem sixTurnRecordGroup61_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 61 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup61Block0_checked
  · exact sixTurnRecordGroup61Block1_checked
  · exact sixTurnRecordGroup61Block2_checked
  · exact sixTurnRecordGroup61Block3_checked
  · exact sixTurnRecordGroup61Block4_checked
  · exact sixTurnRecordGroup61Block5_checked
  · exact sixTurnRecordGroup61Block6_checked
  · exact sixTurnRecordGroup61Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
