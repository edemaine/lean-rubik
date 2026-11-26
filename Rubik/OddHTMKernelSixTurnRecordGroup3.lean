module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup3Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 24 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 25 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 26 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 27 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 28 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 29 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 30 = true := by
  decide +kernel

private theorem sixTurnRecordGroup3Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 31 = true := by
  decide +kernel

theorem sixTurnRecordGroup3_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 3 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup3Block0_checked
  · exact sixTurnRecordGroup3Block1_checked
  · exact sixTurnRecordGroup3Block2_checked
  · exact sixTurnRecordGroup3Block3_checked
  · exact sixTurnRecordGroup3Block4_checked
  · exact sixTurnRecordGroup3Block5_checked
  · exact sixTurnRecordGroup3Block6_checked
  · exact sixTurnRecordGroup3Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
