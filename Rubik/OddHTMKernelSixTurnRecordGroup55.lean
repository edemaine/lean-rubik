module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup55Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 440 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 441 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 442 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 443 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 444 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 445 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 446 = true := by
  decide +kernel

private theorem sixTurnRecordGroup55Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 447 = true := by
  decide +kernel

theorem sixTurnRecordGroup55_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 55 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup55Block0_checked
  · exact sixTurnRecordGroup55Block1_checked
  · exact sixTurnRecordGroup55Block2_checked
  · exact sixTurnRecordGroup55Block3_checked
  · exact sixTurnRecordGroup55Block4_checked
  · exact sixTurnRecordGroup55Block5_checked
  · exact sixTurnRecordGroup55Block6_checked
  · exact sixTurnRecordGroup55Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
