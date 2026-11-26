module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup26Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 208 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 209 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 210 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 211 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 212 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 213 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 214 = true := by
  decide +kernel

private theorem sixTurnRecordGroup26Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 215 = true := by
  decide +kernel

theorem sixTurnRecordGroup26_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 26 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup26Block0_checked
  · exact sixTurnRecordGroup26Block1_checked
  · exact sixTurnRecordGroup26Block2_checked
  · exact sixTurnRecordGroup26Block3_checked
  · exact sixTurnRecordGroup26Block4_checked
  · exact sixTurnRecordGroup26Block5_checked
  · exact sixTurnRecordGroup26Block6_checked
  · exact sixTurnRecordGroup26Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
