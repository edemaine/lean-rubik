module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup29Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 232 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 233 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 234 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 235 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 236 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 237 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 238 = true := by
  decide +kernel

private theorem sixTurnRecordGroup29Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 239 = true := by
  decide +kernel

theorem sixTurnRecordGroup29_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 29 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup29Block0_checked
  · exact sixTurnRecordGroup29Block1_checked
  · exact sixTurnRecordGroup29Block2_checked
  · exact sixTurnRecordGroup29Block3_checked
  · exact sixTurnRecordGroup29Block4_checked
  · exact sixTurnRecordGroup29Block5_checked
  · exact sixTurnRecordGroup29Block6_checked
  · exact sixTurnRecordGroup29Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
