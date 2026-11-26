module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup98Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 784 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 785 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 786 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 787 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 788 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 789 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 790 = true := by
  decide +kernel

private theorem sixTurnRecordGroup98Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 791 = true := by
  decide +kernel

theorem sixTurnRecordGroup98_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 98 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup98Block0_checked
  · exact sixTurnRecordGroup98Block1_checked
  · exact sixTurnRecordGroup98Block2_checked
  · exact sixTurnRecordGroup98Block3_checked
  · exact sixTurnRecordGroup98Block4_checked
  · exact sixTurnRecordGroup98Block5_checked
  · exact sixTurnRecordGroup98Block6_checked
  · exact sixTurnRecordGroup98Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
