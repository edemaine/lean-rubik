module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup102Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 816 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 817 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 818 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 819 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 820 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 821 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 822 = true := by
  decide +kernel

private theorem sixTurnRecordGroup102Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 823 = true := by
  decide +kernel

theorem sixTurnRecordGroup102_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 102 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup102Block0_checked
  · exact sixTurnRecordGroup102Block1_checked
  · exact sixTurnRecordGroup102Block2_checked
  · exact sixTurnRecordGroup102Block3_checked
  · exact sixTurnRecordGroup102Block4_checked
  · exact sixTurnRecordGroup102Block5_checked
  · exact sixTurnRecordGroup102Block6_checked
  · exact sixTurnRecordGroup102Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
