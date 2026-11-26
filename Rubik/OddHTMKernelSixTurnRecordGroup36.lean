module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup36Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 288 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 289 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 290 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 291 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 292 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 293 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 294 = true := by
  decide +kernel

private theorem sixTurnRecordGroup36Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 295 = true := by
  decide +kernel

theorem sixTurnRecordGroup36_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 36 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup36Block0_checked
  · exact sixTurnRecordGroup36Block1_checked
  · exact sixTurnRecordGroup36Block2_checked
  · exact sixTurnRecordGroup36Block3_checked
  · exact sixTurnRecordGroup36Block4_checked
  · exact sixTurnRecordGroup36Block5_checked
  · exact sixTurnRecordGroup36Block6_checked
  · exact sixTurnRecordGroup36Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
