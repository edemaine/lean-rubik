module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup7Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 56 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 57 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 58 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 59 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 60 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 61 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 62 = true := by
  decide +kernel

private theorem sixTurnRecordGroup7Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 63 = true := by
  decide +kernel

theorem sixTurnRecordGroup7_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 7 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup7Block0_checked
  · exact sixTurnRecordGroup7Block1_checked
  · exact sixTurnRecordGroup7Block2_checked
  · exact sixTurnRecordGroup7Block3_checked
  · exact sixTurnRecordGroup7Block4_checked
  · exact sixTurnRecordGroup7Block5_checked
  · exact sixTurnRecordGroup7Block6_checked
  · exact sixTurnRecordGroup7Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
