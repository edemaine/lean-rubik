module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup40Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 320 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 321 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 322 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 323 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 324 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 325 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 326 = true := by
  decide +kernel

private theorem sixTurnRecordGroup40Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 327 = true := by
  decide +kernel

theorem sixTurnRecordGroup40_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 40 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup40Block0_checked
  · exact sixTurnRecordGroup40Block1_checked
  · exact sixTurnRecordGroup40Block2_checked
  · exact sixTurnRecordGroup40Block3_checked
  · exact sixTurnRecordGroup40Block4_checked
  · exact sixTurnRecordGroup40Block5_checked
  · exact sixTurnRecordGroup40Block6_checked
  · exact sixTurnRecordGroup40Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
