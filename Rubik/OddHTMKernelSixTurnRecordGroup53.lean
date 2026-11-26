module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup53Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 424 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 425 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 426 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 427 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 428 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 429 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 430 = true := by
  decide +kernel

private theorem sixTurnRecordGroup53Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 431 = true := by
  decide +kernel

theorem sixTurnRecordGroup53_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 53 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup53Block0_checked
  · exact sixTurnRecordGroup53Block1_checked
  · exact sixTurnRecordGroup53Block2_checked
  · exact sixTurnRecordGroup53Block3_checked
  · exact sixTurnRecordGroup53Block4_checked
  · exact sixTurnRecordGroup53Block5_checked
  · exact sixTurnRecordGroup53Block6_checked
  · exact sixTurnRecordGroup53Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
