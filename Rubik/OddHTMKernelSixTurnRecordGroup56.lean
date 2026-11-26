module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup56Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 448 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 449 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 450 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 451 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 452 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 453 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 454 = true := by
  decide +kernel

private theorem sixTurnRecordGroup56Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 455 = true := by
  decide +kernel

theorem sixTurnRecordGroup56_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 56 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup56Block0_checked
  · exact sixTurnRecordGroup56Block1_checked
  · exact sixTurnRecordGroup56Block2_checked
  · exact sixTurnRecordGroup56Block3_checked
  · exact sixTurnRecordGroup56Block4_checked
  · exact sixTurnRecordGroup56Block5_checked
  · exact sixTurnRecordGroup56Block6_checked
  · exact sixTurnRecordGroup56Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
