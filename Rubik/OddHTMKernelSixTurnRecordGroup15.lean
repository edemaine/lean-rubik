module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup15Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 120 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 121 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 122 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 123 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 124 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 125 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 126 = true := by
  decide +kernel

private theorem sixTurnRecordGroup15Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 127 = true := by
  decide +kernel

theorem sixTurnRecordGroup15_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 15 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup15Block0_checked
  · exact sixTurnRecordGroup15Block1_checked
  · exact sixTurnRecordGroup15Block2_checked
  · exact sixTurnRecordGroup15Block3_checked
  · exact sixTurnRecordGroup15Block4_checked
  · exact sixTurnRecordGroup15Block5_checked
  · exact sixTurnRecordGroup15Block6_checked
  · exact sixTurnRecordGroup15Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
