module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup0Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 0 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 2 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 3 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 4 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 5 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 6 = true := by
  decide +kernel

private theorem sixTurnRecordGroup0Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 7 = true := by
  decide +kernel

theorem sixTurnRecordGroup0_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 0 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup0Block0_checked
  · exact sixTurnRecordGroup0Block1_checked
  · exact sixTurnRecordGroup0Block2_checked
  · exact sixTurnRecordGroup0Block3_checked
  · exact sixTurnRecordGroup0Block4_checked
  · exact sixTurnRecordGroup0Block5_checked
  · exact sixTurnRecordGroup0Block6_checked
  · exact sixTurnRecordGroup0Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
