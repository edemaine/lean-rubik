module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup46Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 368 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 369 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 370 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 371 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 372 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 373 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 374 = true := by
  decide +kernel

private theorem sixTurnRecordGroup46Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 375 = true := by
  decide +kernel

theorem sixTurnRecordGroup46_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 46 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup46Block0_checked
  · exact sixTurnRecordGroup46Block1_checked
  · exact sixTurnRecordGroup46Block2_checked
  · exact sixTurnRecordGroup46Block3_checked
  · exact sixTurnRecordGroup46Block4_checked
  · exact sixTurnRecordGroup46Block5_checked
  · exact sixTurnRecordGroup46Block6_checked
  · exact sixTurnRecordGroup46Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
