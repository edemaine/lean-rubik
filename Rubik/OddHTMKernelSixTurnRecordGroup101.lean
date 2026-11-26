module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup101Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 808 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 809 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 810 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 811 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 812 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 813 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 814 = true := by
  decide +kernel

private theorem sixTurnRecordGroup101Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 815 = true := by
  decide +kernel

theorem sixTurnRecordGroup101_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 101 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup101Block0_checked
  · exact sixTurnRecordGroup101Block1_checked
  · exact sixTurnRecordGroup101Block2_checked
  · exact sixTurnRecordGroup101Block3_checked
  · exact sixTurnRecordGroup101Block4_checked
  · exact sixTurnRecordGroup101Block5_checked
  · exact sixTurnRecordGroup101Block6_checked
  · exact sixTurnRecordGroup101Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
