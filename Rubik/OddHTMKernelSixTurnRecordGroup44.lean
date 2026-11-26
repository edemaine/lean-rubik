module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup44Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 352 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 353 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 354 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 355 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 356 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 357 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 358 = true := by
  decide +kernel

private theorem sixTurnRecordGroup44Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 359 = true := by
  decide +kernel

theorem sixTurnRecordGroup44_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 44 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup44Block0_checked
  · exact sixTurnRecordGroup44Block1_checked
  · exact sixTurnRecordGroup44Block2_checked
  · exact sixTurnRecordGroup44Block3_checked
  · exact sixTurnRecordGroup44Block4_checked
  · exact sixTurnRecordGroup44Block5_checked
  · exact sixTurnRecordGroup44Block6_checked
  · exact sixTurnRecordGroup44Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
