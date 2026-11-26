module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup64Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 512 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 513 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 514 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 515 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 516 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 517 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 518 = true := by
  decide +kernel

private theorem sixTurnRecordGroup64Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 519 = true := by
  decide +kernel

theorem sixTurnRecordGroup64_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 64 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup64Block0_checked
  · exact sixTurnRecordGroup64Block1_checked
  · exact sixTurnRecordGroup64Block2_checked
  · exact sixTurnRecordGroup64Block3_checked
  · exact sixTurnRecordGroup64Block4_checked
  · exact sixTurnRecordGroup64Block5_checked
  · exact sixTurnRecordGroup64Block6_checked
  · exact sixTurnRecordGroup64Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
