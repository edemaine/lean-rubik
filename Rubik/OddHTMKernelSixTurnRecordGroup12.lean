module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup12Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 96 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 97 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 98 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 99 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 100 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 101 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 102 = true := by
  decide +kernel

private theorem sixTurnRecordGroup12Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 103 = true := by
  decide +kernel

theorem sixTurnRecordGroup12_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 12 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup12Block0_checked
  · exact sixTurnRecordGroup12Block1_checked
  · exact sixTurnRecordGroup12Block2_checked
  · exact sixTurnRecordGroup12Block3_checked
  · exact sixTurnRecordGroup12Block4_checked
  · exact sixTurnRecordGroup12Block5_checked
  · exact sixTurnRecordGroup12Block6_checked
  · exact sixTurnRecordGroup12Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
