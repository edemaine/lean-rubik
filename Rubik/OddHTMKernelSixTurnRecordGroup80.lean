module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup80Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 640 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 641 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 642 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 643 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 644 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 645 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 646 = true := by
  decide +kernel

private theorem sixTurnRecordGroup80Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 647 = true := by
  decide +kernel

theorem sixTurnRecordGroup80_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 80 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup80Block0_checked
  · exact sixTurnRecordGroup80Block1_checked
  · exact sixTurnRecordGroup80Block2_checked
  · exact sixTurnRecordGroup80Block3_checked
  · exact sixTurnRecordGroup80Block4_checked
  · exact sixTurnRecordGroup80Block5_checked
  · exact sixTurnRecordGroup80Block6_checked
  · exact sixTurnRecordGroup80Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
