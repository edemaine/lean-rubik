module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup66Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 528 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 529 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 530 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 531 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 532 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 533 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 534 = true := by
  decide +kernel

private theorem sixTurnRecordGroup66Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 535 = true := by
  decide +kernel

theorem sixTurnRecordGroup66_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 66 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup66Block0_checked
  · exact sixTurnRecordGroup66Block1_checked
  · exact sixTurnRecordGroup66Block2_checked
  · exact sixTurnRecordGroup66Block3_checked
  · exact sixTurnRecordGroup66Block4_checked
  · exact sixTurnRecordGroup66Block5_checked
  · exact sixTurnRecordGroup66Block6_checked
  · exact sixTurnRecordGroup66Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
