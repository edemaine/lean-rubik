module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup33Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 264 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 265 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 266 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 267 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 268 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 269 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 270 = true := by
  decide +kernel

private theorem sixTurnRecordGroup33Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 271 = true := by
  decide +kernel

theorem sixTurnRecordGroup33_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 33 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup33Block0_checked
  · exact sixTurnRecordGroup33Block1_checked
  · exact sixTurnRecordGroup33Block2_checked
  · exact sixTurnRecordGroup33Block3_checked
  · exact sixTurnRecordGroup33Block4_checked
  · exact sixTurnRecordGroup33Block5_checked
  · exact sixTurnRecordGroup33Block6_checked
  · exact sixTurnRecordGroup33Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
