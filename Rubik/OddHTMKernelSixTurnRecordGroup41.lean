module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup41Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 328 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 329 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 330 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 331 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 332 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 333 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 334 = true := by
  decide +kernel

private theorem sixTurnRecordGroup41Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 335 = true := by
  decide +kernel

theorem sixTurnRecordGroup41_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 41 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup41Block0_checked
  · exact sixTurnRecordGroup41Block1_checked
  · exact sixTurnRecordGroup41Block2_checked
  · exact sixTurnRecordGroup41Block3_checked
  · exact sixTurnRecordGroup41Block4_checked
  · exact sixTurnRecordGroup41Block5_checked
  · exact sixTurnRecordGroup41Block6_checked
  · exact sixTurnRecordGroup41Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
