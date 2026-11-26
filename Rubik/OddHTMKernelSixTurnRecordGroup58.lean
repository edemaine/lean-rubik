module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup58Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 464 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 465 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 466 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 467 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 468 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 469 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 470 = true := by
  decide +kernel

private theorem sixTurnRecordGroup58Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 471 = true := by
  decide +kernel

theorem sixTurnRecordGroup58_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 58 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup58Block0_checked
  · exact sixTurnRecordGroup58Block1_checked
  · exact sixTurnRecordGroup58Block2_checked
  · exact sixTurnRecordGroup58Block3_checked
  · exact sixTurnRecordGroup58Block4_checked
  · exact sixTurnRecordGroup58Block5_checked
  · exact sixTurnRecordGroup58Block6_checked
  · exact sixTurnRecordGroup58Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
