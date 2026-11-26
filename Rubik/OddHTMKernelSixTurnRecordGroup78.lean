module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup78Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 624 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 625 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 626 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 627 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 628 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 629 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 630 = true := by
  decide +kernel

private theorem sixTurnRecordGroup78Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 631 = true := by
  decide +kernel

theorem sixTurnRecordGroup78_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 78 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup78Block0_checked
  · exact sixTurnRecordGroup78Block1_checked
  · exact sixTurnRecordGroup78Block2_checked
  · exact sixTurnRecordGroup78Block3_checked
  · exact sixTurnRecordGroup78Block4_checked
  · exact sixTurnRecordGroup78Block5_checked
  · exact sixTurnRecordGroup78Block6_checked
  · exact sixTurnRecordGroup78Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
