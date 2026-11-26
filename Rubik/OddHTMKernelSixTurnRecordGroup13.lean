module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup13Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 104 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 105 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 106 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 107 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 108 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 109 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 110 = true := by
  decide +kernel

private theorem sixTurnRecordGroup13Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 111 = true := by
  decide +kernel

theorem sixTurnRecordGroup13_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 13 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup13Block0_checked
  · exact sixTurnRecordGroup13Block1_checked
  · exact sixTurnRecordGroup13Block2_checked
  · exact sixTurnRecordGroup13Block3_checked
  · exact sixTurnRecordGroup13Block4_checked
  · exact sixTurnRecordGroup13Block5_checked
  · exact sixTurnRecordGroup13Block6_checked
  · exact sixTurnRecordGroup13Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
