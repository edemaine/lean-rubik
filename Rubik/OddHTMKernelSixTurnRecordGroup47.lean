module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup47Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 376 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 377 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 378 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 379 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 380 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 381 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 382 = true := by
  decide +kernel

private theorem sixTurnRecordGroup47Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 383 = true := by
  decide +kernel

theorem sixTurnRecordGroup47_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 47 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup47Block0_checked
  · exact sixTurnRecordGroup47Block1_checked
  · exact sixTurnRecordGroup47Block2_checked
  · exact sixTurnRecordGroup47Block3_checked
  · exact sixTurnRecordGroup47Block4_checked
  · exact sixTurnRecordGroup47Block5_checked
  · exact sixTurnRecordGroup47Block6_checked
  · exact sixTurnRecordGroup47Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
