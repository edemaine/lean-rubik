module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup30Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 240 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 241 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 242 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 243 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 244 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 245 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 246 = true := by
  decide +kernel

private theorem sixTurnRecordGroup30Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 247 = true := by
  decide +kernel

theorem sixTurnRecordGroup30_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 30 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup30Block0_checked
  · exact sixTurnRecordGroup30Block1_checked
  · exact sixTurnRecordGroup30Block2_checked
  · exact sixTurnRecordGroup30Block3_checked
  · exact sixTurnRecordGroup30Block4_checked
  · exact sixTurnRecordGroup30Block5_checked
  · exact sixTurnRecordGroup30Block6_checked
  · exact sixTurnRecordGroup30Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
