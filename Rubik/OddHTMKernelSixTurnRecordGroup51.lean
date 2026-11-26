module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup51Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 408 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 409 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 410 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 411 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 412 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 413 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 414 = true := by
  decide +kernel

private theorem sixTurnRecordGroup51Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 415 = true := by
  decide +kernel

theorem sixTurnRecordGroup51_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 51 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup51Block0_checked
  · exact sixTurnRecordGroup51Block1_checked
  · exact sixTurnRecordGroup51Block2_checked
  · exact sixTurnRecordGroup51Block3_checked
  · exact sixTurnRecordGroup51Block4_checked
  · exact sixTurnRecordGroup51Block5_checked
  · exact sixTurnRecordGroup51Block6_checked
  · exact sixTurnRecordGroup51Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
