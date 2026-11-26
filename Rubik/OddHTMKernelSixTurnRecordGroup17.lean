module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup17Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 136 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 137 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 138 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 139 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 140 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 141 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 142 = true := by
  decide +kernel

private theorem sixTurnRecordGroup17Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 143 = true := by
  decide +kernel

theorem sixTurnRecordGroup17_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 17 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup17Block0_checked
  · exact sixTurnRecordGroup17Block1_checked
  · exact sixTurnRecordGroup17Block2_checked
  · exact sixTurnRecordGroup17Block3_checked
  · exact sixTurnRecordGroup17Block4_checked
  · exact sixTurnRecordGroup17Block5_checked
  · exact sixTurnRecordGroup17Block6_checked
  · exact sixTurnRecordGroup17Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
