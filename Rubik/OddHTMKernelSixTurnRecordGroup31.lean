module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup31Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 248 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 249 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 250 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 251 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 252 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 253 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 254 = true := by
  decide +kernel

private theorem sixTurnRecordGroup31Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 255 = true := by
  decide +kernel

theorem sixTurnRecordGroup31_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 31 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup31Block0_checked
  · exact sixTurnRecordGroup31Block1_checked
  · exact sixTurnRecordGroup31Block2_checked
  · exact sixTurnRecordGroup31Block3_checked
  · exact sixTurnRecordGroup31Block4_checked
  · exact sixTurnRecordGroup31Block5_checked
  · exact sixTurnRecordGroup31Block6_checked
  · exact sixTurnRecordGroup31Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
