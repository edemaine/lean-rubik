module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup38Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 304 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 305 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 306 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 307 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 308 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 309 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 310 = true := by
  decide +kernel

private theorem sixTurnRecordGroup38Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 311 = true := by
  decide +kernel

theorem sixTurnRecordGroup38_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 38 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup38Block0_checked
  · exact sixTurnRecordGroup38Block1_checked
  · exact sixTurnRecordGroup38Block2_checked
  · exact sixTurnRecordGroup38Block3_checked
  · exact sixTurnRecordGroup38Block4_checked
  · exact sixTurnRecordGroup38Block5_checked
  · exact sixTurnRecordGroup38Block6_checked
  · exact sixTurnRecordGroup38Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
