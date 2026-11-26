module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup9Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 72 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 73 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 74 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 75 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 76 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 77 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 78 = true := by
  decide +kernel

private theorem sixTurnRecordGroup9Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 79 = true := by
  decide +kernel

theorem sixTurnRecordGroup9_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 9 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup9Block0_checked
  · exact sixTurnRecordGroup9Block1_checked
  · exact sixTurnRecordGroup9Block2_checked
  · exact sixTurnRecordGroup9Block3_checked
  · exact sixTurnRecordGroup9Block4_checked
  · exact sixTurnRecordGroup9Block5_checked
  · exact sixTurnRecordGroup9Block6_checked
  · exact sixTurnRecordGroup9Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
