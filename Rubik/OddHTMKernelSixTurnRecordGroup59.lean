module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup59Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 472 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 473 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 474 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 475 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 476 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 477 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 478 = true := by
  decide +kernel

private theorem sixTurnRecordGroup59Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 479 = true := by
  decide +kernel

theorem sixTurnRecordGroup59_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 59 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup59Block0_checked
  · exact sixTurnRecordGroup59Block1_checked
  · exact sixTurnRecordGroup59Block2_checked
  · exact sixTurnRecordGroup59Block3_checked
  · exact sixTurnRecordGroup59Block4_checked
  · exact sixTurnRecordGroup59Block5_checked
  · exact sixTurnRecordGroup59Block6_checked
  · exact sixTurnRecordGroup59Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
