module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup2Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 16 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 17 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 18 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 19 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 20 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 21 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 22 = true := by
  decide +kernel

private theorem sixTurnRecordGroup2Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 23 = true := by
  decide +kernel

theorem sixTurnRecordGroup2_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 2 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup2Block0_checked
  · exact sixTurnRecordGroup2Block1_checked
  · exact sixTurnRecordGroup2Block2_checked
  · exact sixTurnRecordGroup2Block3_checked
  · exact sixTurnRecordGroup2Block4_checked
  · exact sixTurnRecordGroup2Block5_checked
  · exact sixTurnRecordGroup2Block6_checked
  · exact sixTurnRecordGroup2Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
