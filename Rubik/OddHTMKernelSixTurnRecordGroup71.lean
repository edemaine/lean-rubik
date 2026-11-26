module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup71Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 568 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 569 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 570 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 571 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 572 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 573 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 574 = true := by
  decide +kernel

private theorem sixTurnRecordGroup71Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 575 = true := by
  decide +kernel

theorem sixTurnRecordGroup71_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 71 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup71Block0_checked
  · exact sixTurnRecordGroup71Block1_checked
  · exact sixTurnRecordGroup71Block2_checked
  · exact sixTurnRecordGroup71Block3_checked
  · exact sixTurnRecordGroup71Block4_checked
  · exact sixTurnRecordGroup71Block5_checked
  · exact sixTurnRecordGroup71Block6_checked
  · exact sixTurnRecordGroup71Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
