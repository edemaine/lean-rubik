module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup1Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 8 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 9 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 10 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 11 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 12 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 13 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 14 = true := by
  decide +kernel

private theorem sixTurnRecordGroup1Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 15 = true := by
  decide +kernel

theorem sixTurnRecordGroup1_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 1 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup1Block0_checked
  · exact sixTurnRecordGroup1Block1_checked
  · exact sixTurnRecordGroup1Block2_checked
  · exact sixTurnRecordGroup1Block3_checked
  · exact sixTurnRecordGroup1Block4_checked
  · exact sixTurnRecordGroup1Block5_checked
  · exact sixTurnRecordGroup1Block6_checked
  · exact sixTurnRecordGroup1Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
