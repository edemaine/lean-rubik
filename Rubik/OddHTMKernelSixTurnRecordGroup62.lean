module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup62Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 496 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 497 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 498 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 499 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 500 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 501 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 502 = true := by
  decide +kernel

private theorem sixTurnRecordGroup62Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 503 = true := by
  decide +kernel

theorem sixTurnRecordGroup62_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 62 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup62Block0_checked
  · exact sixTurnRecordGroup62Block1_checked
  · exact sixTurnRecordGroup62Block2_checked
  · exact sixTurnRecordGroup62Block3_checked
  · exact sixTurnRecordGroup62Block4_checked
  · exact sixTurnRecordGroup62Block5_checked
  · exact sixTurnRecordGroup62Block6_checked
  · exact sixTurnRecordGroup62Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
