module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup86Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 688 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 689 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 690 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 691 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 692 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 693 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 694 = true := by
  decide +kernel

private theorem sixTurnRecordGroup86Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 695 = true := by
  decide +kernel

theorem sixTurnRecordGroup86_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 86 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup86Block0_checked
  · exact sixTurnRecordGroup86Block1_checked
  · exact sixTurnRecordGroup86Block2_checked
  · exact sixTurnRecordGroup86Block3_checked
  · exact sixTurnRecordGroup86Block4_checked
  · exact sixTurnRecordGroup86Block5_checked
  · exact sixTurnRecordGroup86Block6_checked
  · exact sixTurnRecordGroup86Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
