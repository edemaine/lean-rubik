module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup82Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 656 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 657 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 658 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 659 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 660 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 661 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 662 = true := by
  decide +kernel

private theorem sixTurnRecordGroup82Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 663 = true := by
  decide +kernel

theorem sixTurnRecordGroup82_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 82 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup82Block0_checked
  · exact sixTurnRecordGroup82Block1_checked
  · exact sixTurnRecordGroup82Block2_checked
  · exact sixTurnRecordGroup82Block3_checked
  · exact sixTurnRecordGroup82Block4_checked
  · exact sixTurnRecordGroup82Block5_checked
  · exact sixTurnRecordGroup82Block6_checked
  · exact sixTurnRecordGroup82Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
