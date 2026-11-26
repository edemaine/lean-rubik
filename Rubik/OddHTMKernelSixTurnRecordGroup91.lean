module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup91Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 728 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 729 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 730 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 731 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 732 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 733 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 734 = true := by
  decide +kernel

private theorem sixTurnRecordGroup91Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 735 = true := by
  decide +kernel

theorem sixTurnRecordGroup91_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 91 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup91Block0_checked
  · exact sixTurnRecordGroup91Block1_checked
  · exact sixTurnRecordGroup91Block2_checked
  · exact sixTurnRecordGroup91Block3_checked
  · exact sixTurnRecordGroup91Block4_checked
  · exact sixTurnRecordGroup91Block5_checked
  · exact sixTurnRecordGroup91Block6_checked
  · exact sixTurnRecordGroup91Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
