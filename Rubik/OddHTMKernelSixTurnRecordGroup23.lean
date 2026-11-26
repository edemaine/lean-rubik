module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup23Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 184 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 185 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 186 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 187 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 188 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 189 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 190 = true := by
  decide +kernel

private theorem sixTurnRecordGroup23Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 191 = true := by
  decide +kernel

theorem sixTurnRecordGroup23_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 23 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup23Block0_checked
  · exact sixTurnRecordGroup23Block1_checked
  · exact sixTurnRecordGroup23Block2_checked
  · exact sixTurnRecordGroup23Block3_checked
  · exact sixTurnRecordGroup23Block4_checked
  · exact sixTurnRecordGroup23Block5_checked
  · exact sixTurnRecordGroup23Block6_checked
  · exact sixTurnRecordGroup23Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
