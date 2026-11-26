module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup11Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 88 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 89 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 90 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 91 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 92 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 93 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 94 = true := by
  decide +kernel

private theorem sixTurnRecordGroup11Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 95 = true := by
  decide +kernel

theorem sixTurnRecordGroup11_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 11 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup11Block0_checked
  · exact sixTurnRecordGroup11Block1_checked
  · exact sixTurnRecordGroup11Block2_checked
  · exact sixTurnRecordGroup11Block3_checked
  · exact sixTurnRecordGroup11Block4_checked
  · exact sixTurnRecordGroup11Block5_checked
  · exact sixTurnRecordGroup11Block6_checked
  · exact sixTurnRecordGroup11Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
