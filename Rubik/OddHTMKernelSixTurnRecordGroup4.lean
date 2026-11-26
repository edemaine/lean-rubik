module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup4Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 32 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 33 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 34 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 35 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 36 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 37 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 38 = true := by
  decide +kernel

private theorem sixTurnRecordGroup4Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 39 = true := by
  decide +kernel

theorem sixTurnRecordGroup4_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 4 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup4Block0_checked
  · exact sixTurnRecordGroup4Block1_checked
  · exact sixTurnRecordGroup4Block2_checked
  · exact sixTurnRecordGroup4Block3_checked
  · exact sixTurnRecordGroup4Block4_checked
  · exact sixTurnRecordGroup4Block5_checked
  · exact sixTurnRecordGroup4Block6_checked
  · exact sixTurnRecordGroup4Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
