module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup81Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 648 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 649 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 650 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 651 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 652 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 653 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 654 = true := by
  decide +kernel

private theorem sixTurnRecordGroup81Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 655 = true := by
  decide +kernel

theorem sixTurnRecordGroup81_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 81 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup81Block0_checked
  · exact sixTurnRecordGroup81Block1_checked
  · exact sixTurnRecordGroup81Block2_checked
  · exact sixTurnRecordGroup81Block3_checked
  · exact sixTurnRecordGroup81Block4_checked
  · exact sixTurnRecordGroup81Block5_checked
  · exact sixTurnRecordGroup81Block6_checked
  · exact sixTurnRecordGroup81Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
