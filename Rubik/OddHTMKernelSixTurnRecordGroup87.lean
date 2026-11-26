module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup87Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 696 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 697 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 698 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 699 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 700 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 701 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 702 = true := by
  decide +kernel

private theorem sixTurnRecordGroup87Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 703 = true := by
  decide +kernel

theorem sixTurnRecordGroup87_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 87 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup87Block0_checked
  · exact sixTurnRecordGroup87Block1_checked
  · exact sixTurnRecordGroup87Block2_checked
  · exact sixTurnRecordGroup87Block3_checked
  · exact sixTurnRecordGroup87Block4_checked
  · exact sixTurnRecordGroup87Block5_checked
  · exact sixTurnRecordGroup87Block6_checked
  · exact sixTurnRecordGroup87Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
