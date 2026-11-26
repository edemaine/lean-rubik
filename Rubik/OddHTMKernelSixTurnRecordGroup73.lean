module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup73Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 584 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 585 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 586 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 587 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 588 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 589 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 590 = true := by
  decide +kernel

private theorem sixTurnRecordGroup73Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 591 = true := by
  decide +kernel

theorem sixTurnRecordGroup73_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 73 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup73Block0_checked
  · exact sixTurnRecordGroup73Block1_checked
  · exact sixTurnRecordGroup73Block2_checked
  · exact sixTurnRecordGroup73Block3_checked
  · exact sixTurnRecordGroup73Block4_checked
  · exact sixTurnRecordGroup73Block5_checked
  · exact sixTurnRecordGroup73Block6_checked
  · exact sixTurnRecordGroup73Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
