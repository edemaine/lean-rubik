module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup49Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 392 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 393 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 394 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 395 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 396 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 397 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 398 = true := by
  decide +kernel

private theorem sixTurnRecordGroup49Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 399 = true := by
  decide +kernel

theorem sixTurnRecordGroup49_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 49 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup49Block0_checked
  · exact sixTurnRecordGroup49Block1_checked
  · exact sixTurnRecordGroup49Block2_checked
  · exact sixTurnRecordGroup49Block3_checked
  · exact sixTurnRecordGroup49Block4_checked
  · exact sixTurnRecordGroup49Block5_checked
  · exact sixTurnRecordGroup49Block6_checked
  · exact sixTurnRecordGroup49Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
