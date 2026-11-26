module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup35Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 280 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 281 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 282 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 283 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 284 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 285 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 286 = true := by
  decide +kernel

private theorem sixTurnRecordGroup35Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 287 = true := by
  decide +kernel

theorem sixTurnRecordGroup35_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 35 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup35Block0_checked
  · exact sixTurnRecordGroup35Block1_checked
  · exact sixTurnRecordGroup35Block2_checked
  · exact sixTurnRecordGroup35Block3_checked
  · exact sixTurnRecordGroup35Block4_checked
  · exact sixTurnRecordGroup35Block5_checked
  · exact sixTurnRecordGroup35Block6_checked
  · exact sixTurnRecordGroup35Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
