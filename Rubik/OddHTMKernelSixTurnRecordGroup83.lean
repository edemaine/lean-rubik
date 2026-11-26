module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup83Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 664 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 665 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 666 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 667 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 668 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 669 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 670 = true := by
  decide +kernel

private theorem sixTurnRecordGroup83Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 671 = true := by
  decide +kernel

theorem sixTurnRecordGroup83_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 83 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup83Block0_checked
  · exact sixTurnRecordGroup83Block1_checked
  · exact sixTurnRecordGroup83Block2_checked
  · exact sixTurnRecordGroup83Block3_checked
  · exact sixTurnRecordGroup83Block4_checked
  · exact sixTurnRecordGroup83Block5_checked
  · exact sixTurnRecordGroup83Block6_checked
  · exact sixTurnRecordGroup83Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
