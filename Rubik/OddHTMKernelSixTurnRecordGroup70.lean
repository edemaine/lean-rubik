module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup70Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 560 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 561 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 562 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 563 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 564 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 565 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 566 = true := by
  decide +kernel

private theorem sixTurnRecordGroup70Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 567 = true := by
  decide +kernel

theorem sixTurnRecordGroup70_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 70 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup70Block0_checked
  · exact sixTurnRecordGroup70Block1_checked
  · exact sixTurnRecordGroup70Block2_checked
  · exact sixTurnRecordGroup70Block3_checked
  · exact sixTurnRecordGroup70Block4_checked
  · exact sixTurnRecordGroup70Block5_checked
  · exact sixTurnRecordGroup70Block6_checked
  · exact sixTurnRecordGroup70Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
