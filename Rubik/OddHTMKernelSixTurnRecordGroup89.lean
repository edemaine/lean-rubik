module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup89Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 712 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 713 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 714 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 715 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 716 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 717 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 718 = true := by
  decide +kernel

private theorem sixTurnRecordGroup89Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 719 = true := by
  decide +kernel

theorem sixTurnRecordGroup89_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 89 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup89Block0_checked
  · exact sixTurnRecordGroup89Block1_checked
  · exact sixTurnRecordGroup89Block2_checked
  · exact sixTurnRecordGroup89Block3_checked
  · exact sixTurnRecordGroup89Block4_checked
  · exact sixTurnRecordGroup89Block5_checked
  · exact sixTurnRecordGroup89Block6_checked
  · exact sixTurnRecordGroup89Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
