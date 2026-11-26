module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup57Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 456 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 457 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 458 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 459 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 460 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 461 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 462 = true := by
  decide +kernel

private theorem sixTurnRecordGroup57Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 463 = true := by
  decide +kernel

theorem sixTurnRecordGroup57_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 57 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup57Block0_checked
  · exact sixTurnRecordGroup57Block1_checked
  · exact sixTurnRecordGroup57Block2_checked
  · exact sixTurnRecordGroup57Block3_checked
  · exact sixTurnRecordGroup57Block4_checked
  · exact sixTurnRecordGroup57Block5_checked
  · exact sixTurnRecordGroup57Block6_checked
  · exact sixTurnRecordGroup57Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
