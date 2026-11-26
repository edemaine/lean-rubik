module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup16Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 128 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 129 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 130 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 131 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 132 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 133 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 134 = true := by
  decide +kernel

private theorem sixTurnRecordGroup16Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 135 = true := by
  decide +kernel

theorem sixTurnRecordGroup16_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 16 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup16Block0_checked
  · exact sixTurnRecordGroup16Block1_checked
  · exact sixTurnRecordGroup16Block2_checked
  · exact sixTurnRecordGroup16Block3_checked
  · exact sixTurnRecordGroup16Block4_checked
  · exact sixTurnRecordGroup16Block5_checked
  · exact sixTurnRecordGroup16Block6_checked
  · exact sixTurnRecordGroup16Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
