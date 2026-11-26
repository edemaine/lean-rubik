module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup45Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 360 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 361 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 362 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 363 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 364 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 365 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 366 = true := by
  decide +kernel

private theorem sixTurnRecordGroup45Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 367 = true := by
  decide +kernel

theorem sixTurnRecordGroup45_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 45 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup45Block0_checked
  · exact sixTurnRecordGroup45Block1_checked
  · exact sixTurnRecordGroup45Block2_checked
  · exact sixTurnRecordGroup45Block3_checked
  · exact sixTurnRecordGroup45Block4_checked
  · exact sixTurnRecordGroup45Block5_checked
  · exact sixTurnRecordGroup45Block6_checked
  · exact sixTurnRecordGroup45Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
