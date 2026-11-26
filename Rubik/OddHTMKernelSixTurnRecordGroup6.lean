module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup6Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 48 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 49 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 50 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 51 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 52 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 53 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 54 = true := by
  decide +kernel

private theorem sixTurnRecordGroup6Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 55 = true := by
  decide +kernel

theorem sixTurnRecordGroup6_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 6 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup6Block0_checked
  · exact sixTurnRecordGroup6Block1_checked
  · exact sixTurnRecordGroup6Block2_checked
  · exact sixTurnRecordGroup6Block3_checked
  · exact sixTurnRecordGroup6Block4_checked
  · exact sixTurnRecordGroup6Block5_checked
  · exact sixTurnRecordGroup6Block6_checked
  · exact sixTurnRecordGroup6Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
