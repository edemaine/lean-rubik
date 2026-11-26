module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup39Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 312 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 313 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 314 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 315 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 316 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 317 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 318 = true := by
  decide +kernel

private theorem sixTurnRecordGroup39Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 319 = true := by
  decide +kernel

theorem sixTurnRecordGroup39_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 39 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup39Block0_checked
  · exact sixTurnRecordGroup39Block1_checked
  · exact sixTurnRecordGroup39Block2_checked
  · exact sixTurnRecordGroup39Block3_checked
  · exact sixTurnRecordGroup39Block4_checked
  · exact sixTurnRecordGroup39Block5_checked
  · exact sixTurnRecordGroup39Block6_checked
  · exact sixTurnRecordGroup39Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
