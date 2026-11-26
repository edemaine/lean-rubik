module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup79Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 632 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 633 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 634 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 635 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 636 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 637 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 638 = true := by
  decide +kernel

private theorem sixTurnRecordGroup79Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 639 = true := by
  decide +kernel

theorem sixTurnRecordGroup79_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 79 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup79Block0_checked
  · exact sixTurnRecordGroup79Block1_checked
  · exact sixTurnRecordGroup79Block2_checked
  · exact sixTurnRecordGroup79Block3_checked
  · exact sixTurnRecordGroup79Block4_checked
  · exact sixTurnRecordGroup79Block5_checked
  · exact sixTurnRecordGroup79Block6_checked
  · exact sixTurnRecordGroup79Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
