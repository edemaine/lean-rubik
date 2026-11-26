module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup19Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 152 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 153 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 154 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 155 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 156 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 157 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 158 = true := by
  decide +kernel

private theorem sixTurnRecordGroup19Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 159 = true := by
  decide +kernel

theorem sixTurnRecordGroup19_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 19 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup19Block0_checked
  · exact sixTurnRecordGroup19Block1_checked
  · exact sixTurnRecordGroup19Block2_checked
  · exact sixTurnRecordGroup19Block3_checked
  · exact sixTurnRecordGroup19Block4_checked
  · exact sixTurnRecordGroup19Block5_checked
  · exact sixTurnRecordGroup19Block6_checked
  · exact sixTurnRecordGroup19Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
