module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup72Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 576 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 577 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 578 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 579 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 580 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 581 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 582 = true := by
  decide +kernel

private theorem sixTurnRecordGroup72Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 583 = true := by
  decide +kernel

theorem sixTurnRecordGroup72_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 72 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup72Block0_checked
  · exact sixTurnRecordGroup72Block1_checked
  · exact sixTurnRecordGroup72Block2_checked
  · exact sixTurnRecordGroup72Block3_checked
  · exact sixTurnRecordGroup72Block4_checked
  · exact sixTurnRecordGroup72Block5_checked
  · exact sixTurnRecordGroup72Block6_checked
  · exact sixTurnRecordGroup72Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
