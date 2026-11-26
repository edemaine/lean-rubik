module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup42Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 336 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 337 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 338 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 339 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 340 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 341 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 342 = true := by
  decide +kernel

private theorem sixTurnRecordGroup42Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 343 = true := by
  decide +kernel

theorem sixTurnRecordGroup42_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 42 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup42Block0_checked
  · exact sixTurnRecordGroup42Block1_checked
  · exact sixTurnRecordGroup42Block2_checked
  · exact sixTurnRecordGroup42Block3_checked
  · exact sixTurnRecordGroup42Block4_checked
  · exact sixTurnRecordGroup42Block5_checked
  · exact sixTurnRecordGroup42Block6_checked
  · exact sixTurnRecordGroup42Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
