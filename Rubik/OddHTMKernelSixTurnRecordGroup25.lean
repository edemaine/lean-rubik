module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup25Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 200 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 201 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 202 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 203 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 204 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 205 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 206 = true := by
  decide +kernel

private theorem sixTurnRecordGroup25Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 207 = true := by
  decide +kernel

theorem sixTurnRecordGroup25_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 25 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup25Block0_checked
  · exact sixTurnRecordGroup25Block1_checked
  · exact sixTurnRecordGroup25Block2_checked
  · exact sixTurnRecordGroup25Block3_checked
  · exact sixTurnRecordGroup25Block4_checked
  · exact sixTurnRecordGroup25Block5_checked
  · exact sixTurnRecordGroup25Block6_checked
  · exact sixTurnRecordGroup25Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
