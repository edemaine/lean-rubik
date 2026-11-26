module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup28Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 224 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 225 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 226 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 227 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 228 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 229 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 230 = true := by
  decide +kernel

private theorem sixTurnRecordGroup28Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 231 = true := by
  decide +kernel

theorem sixTurnRecordGroup28_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 28 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup28Block0_checked
  · exact sixTurnRecordGroup28Block1_checked
  · exact sixTurnRecordGroup28Block2_checked
  · exact sixTurnRecordGroup28Block3_checked
  · exact sixTurnRecordGroup28Block4_checked
  · exact sixTurnRecordGroup28Block5_checked
  · exact sixTurnRecordGroup28Block6_checked
  · exact sixTurnRecordGroup28Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
