module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup24Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 192 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 193 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 194 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 195 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 196 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 197 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 198 = true := by
  decide +kernel

private theorem sixTurnRecordGroup24Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 199 = true := by
  decide +kernel

theorem sixTurnRecordGroup24_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 24 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup24Block0_checked
  · exact sixTurnRecordGroup24Block1_checked
  · exact sixTurnRecordGroup24Block2_checked
  · exact sixTurnRecordGroup24Block3_checked
  · exact sixTurnRecordGroup24Block4_checked
  · exact sixTurnRecordGroup24Block5_checked
  · exact sixTurnRecordGroup24Block6_checked
  · exact sixTurnRecordGroup24Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
