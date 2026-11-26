module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup93Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 744 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 745 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 746 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 747 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 748 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 749 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 750 = true := by
  decide +kernel

private theorem sixTurnRecordGroup93Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 751 = true := by
  decide +kernel

theorem sixTurnRecordGroup93_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 93 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup93Block0_checked
  · exact sixTurnRecordGroup93Block1_checked
  · exact sixTurnRecordGroup93Block2_checked
  · exact sixTurnRecordGroup93Block3_checked
  · exact sixTurnRecordGroup93Block4_checked
  · exact sixTurnRecordGroup93Block5_checked
  · exact sixTurnRecordGroup93Block6_checked
  · exact sixTurnRecordGroup93Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
