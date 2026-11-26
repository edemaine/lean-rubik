module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup60Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 480 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 481 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 482 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 483 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 484 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 485 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 486 = true := by
  decide +kernel

private theorem sixTurnRecordGroup60Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 487 = true := by
  decide +kernel

theorem sixTurnRecordGroup60_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 60 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup60Block0_checked
  · exact sixTurnRecordGroup60Block1_checked
  · exact sixTurnRecordGroup60Block2_checked
  · exact sixTurnRecordGroup60Block3_checked
  · exact sixTurnRecordGroup60Block4_checked
  · exact sixTurnRecordGroup60Block5_checked
  · exact sixTurnRecordGroup60Block6_checked
  · exact sixTurnRecordGroup60Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
