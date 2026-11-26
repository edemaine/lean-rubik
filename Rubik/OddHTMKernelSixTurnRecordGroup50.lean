module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup50Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 400 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 401 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 402 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 403 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 404 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 405 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 406 = true := by
  decide +kernel

private theorem sixTurnRecordGroup50Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 407 = true := by
  decide +kernel

theorem sixTurnRecordGroup50_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 50 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup50Block0_checked
  · exact sixTurnRecordGroup50Block1_checked
  · exact sixTurnRecordGroup50Block2_checked
  · exact sixTurnRecordGroup50Block3_checked
  · exact sixTurnRecordGroup50Block4_checked
  · exact sixTurnRecordGroup50Block5_checked
  · exact sixTurnRecordGroup50Block6_checked
  · exact sixTurnRecordGroup50Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
