module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup100Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 800 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 801 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 802 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 803 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 804 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 805 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 806 = true := by
  decide +kernel

private theorem sixTurnRecordGroup100Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 807 = true := by
  decide +kernel

theorem sixTurnRecordGroup100_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 100 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup100Block0_checked
  · exact sixTurnRecordGroup100Block1_checked
  · exact sixTurnRecordGroup100Block2_checked
  · exact sixTurnRecordGroup100Block3_checked
  · exact sixTurnRecordGroup100Block4_checked
  · exact sixTurnRecordGroup100Block5_checked
  · exact sixTurnRecordGroup100Block6_checked
  · exact sixTurnRecordGroup100Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
