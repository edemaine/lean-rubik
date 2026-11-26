module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup43Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 344 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 345 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 346 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 347 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 348 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 349 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 350 = true := by
  decide +kernel

private theorem sixTurnRecordGroup43Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 351 = true := by
  decide +kernel

theorem sixTurnRecordGroup43_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 43 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup43Block0_checked
  · exact sixTurnRecordGroup43Block1_checked
  · exact sixTurnRecordGroup43Block2_checked
  · exact sixTurnRecordGroup43Block3_checked
  · exact sixTurnRecordGroup43Block4_checked
  · exact sixTurnRecordGroup43Block5_checked
  · exact sixTurnRecordGroup43Block6_checked
  · exact sixTurnRecordGroup43Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
