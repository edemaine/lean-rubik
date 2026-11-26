module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup27Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 216 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 217 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 218 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 219 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 220 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 221 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 222 = true := by
  decide +kernel

private theorem sixTurnRecordGroup27Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 223 = true := by
  decide +kernel

theorem sixTurnRecordGroup27_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 27 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup27Block0_checked
  · exact sixTurnRecordGroup27Block1_checked
  · exact sixTurnRecordGroup27Block2_checked
  · exact sixTurnRecordGroup27Block3_checked
  · exact sixTurnRecordGroup27Block4_checked
  · exact sixTurnRecordGroup27Block5_checked
  · exact sixTurnRecordGroup27Block6_checked
  · exact sixTurnRecordGroup27Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
