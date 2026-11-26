module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup75Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 600 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 601 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 602 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 603 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 604 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 605 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 606 = true := by
  decide +kernel

private theorem sixTurnRecordGroup75Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 607 = true := by
  decide +kernel

theorem sixTurnRecordGroup75_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 75 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup75Block0_checked
  · exact sixTurnRecordGroup75Block1_checked
  · exact sixTurnRecordGroup75Block2_checked
  · exact sixTurnRecordGroup75Block3_checked
  · exact sixTurnRecordGroup75Block4_checked
  · exact sixTurnRecordGroup75Block5_checked
  · exact sixTurnRecordGroup75Block6_checked
  · exact sixTurnRecordGroup75Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
