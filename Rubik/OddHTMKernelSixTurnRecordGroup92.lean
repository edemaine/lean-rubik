module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup92Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 736 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 737 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 738 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 739 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 740 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 741 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 742 = true := by
  decide +kernel

private theorem sixTurnRecordGroup92Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 743 = true := by
  decide +kernel

theorem sixTurnRecordGroup92_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 92 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup92Block0_checked
  · exact sixTurnRecordGroup92Block1_checked
  · exact sixTurnRecordGroup92Block2_checked
  · exact sixTurnRecordGroup92Block3_checked
  · exact sixTurnRecordGroup92Block4_checked
  · exact sixTurnRecordGroup92Block5_checked
  · exact sixTurnRecordGroup92Block6_checked
  · exact sixTurnRecordGroup92Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
