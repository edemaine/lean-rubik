module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup10Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 80 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 81 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 82 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 83 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 84 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 85 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 86 = true := by
  decide +kernel

private theorem sixTurnRecordGroup10Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 87 = true := by
  decide +kernel

theorem sixTurnRecordGroup10_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 10 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup10Block0_checked
  · exact sixTurnRecordGroup10Block1_checked
  · exact sixTurnRecordGroup10Block2_checked
  · exact sixTurnRecordGroup10Block3_checked
  · exact sixTurnRecordGroup10Block4_checked
  · exact sixTurnRecordGroup10Block5_checked
  · exact sixTurnRecordGroup10Block6_checked
  · exact sixTurnRecordGroup10Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
