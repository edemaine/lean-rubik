module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup94Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 752 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 753 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 754 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 755 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 756 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 757 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 758 = true := by
  decide +kernel

private theorem sixTurnRecordGroup94Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 759 = true := by
  decide +kernel

theorem sixTurnRecordGroup94_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 94 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup94Block0_checked
  · exact sixTurnRecordGroup94Block1_checked
  · exact sixTurnRecordGroup94Block2_checked
  · exact sixTurnRecordGroup94Block3_checked
  · exact sixTurnRecordGroup94Block4_checked
  · exact sixTurnRecordGroup94Block5_checked
  · exact sixTurnRecordGroup94Block6_checked
  · exact sixTurnRecordGroup94Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
