module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup34Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 272 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 273 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 274 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 275 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 276 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 277 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 278 = true := by
  decide +kernel

private theorem sixTurnRecordGroup34Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 279 = true := by
  decide +kernel

theorem sixTurnRecordGroup34_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 34 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup34Block0_checked
  · exact sixTurnRecordGroup34Block1_checked
  · exact sixTurnRecordGroup34Block2_checked
  · exact sixTurnRecordGroup34Block3_checked
  · exact sixTurnRecordGroup34Block4_checked
  · exact sixTurnRecordGroup34Block5_checked
  · exact sixTurnRecordGroup34Block6_checked
  · exact sixTurnRecordGroup34Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
