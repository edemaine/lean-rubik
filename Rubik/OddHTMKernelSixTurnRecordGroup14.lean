module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup14Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 112 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 113 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 114 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 115 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 116 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 117 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 118 = true := by
  decide +kernel

private theorem sixTurnRecordGroup14Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 119 = true := by
  decide +kernel

theorem sixTurnRecordGroup14_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 14 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup14Block0_checked
  · exact sixTurnRecordGroup14Block1_checked
  · exact sixTurnRecordGroup14Block2_checked
  · exact sixTurnRecordGroup14Block3_checked
  · exact sixTurnRecordGroup14Block4_checked
  · exact sixTurnRecordGroup14Block5_checked
  · exact sixTurnRecordGroup14Block6_checked
  · exact sixTurnRecordGroup14Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
