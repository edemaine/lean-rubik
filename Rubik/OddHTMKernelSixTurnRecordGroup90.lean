module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup90Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 720 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 721 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 722 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 723 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 724 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 725 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 726 = true := by
  decide +kernel

private theorem sixTurnRecordGroup90Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 727 = true := by
  decide +kernel

theorem sixTurnRecordGroup90_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 90 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup90Block0_checked
  · exact sixTurnRecordGroup90Block1_checked
  · exact sixTurnRecordGroup90Block2_checked
  · exact sixTurnRecordGroup90Block3_checked
  · exact sixTurnRecordGroup90Block4_checked
  · exact sixTurnRecordGroup90Block5_checked
  · exact sixTurnRecordGroup90Block6_checked
  · exact sixTurnRecordGroup90Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
