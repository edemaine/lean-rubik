module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup52Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 416 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 417 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 418 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 419 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 420 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 421 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 422 = true := by
  decide +kernel

private theorem sixTurnRecordGroup52Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 423 = true := by
  decide +kernel

theorem sixTurnRecordGroup52_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 52 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup52Block0_checked
  · exact sixTurnRecordGroup52Block1_checked
  · exact sixTurnRecordGroup52Block2_checked
  · exact sixTurnRecordGroup52Block3_checked
  · exact sixTurnRecordGroup52Block4_checked
  · exact sixTurnRecordGroup52Block5_checked
  · exact sixTurnRecordGroup52Block6_checked
  · exact sixTurnRecordGroup52Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
