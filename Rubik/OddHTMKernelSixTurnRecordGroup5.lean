module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup5Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 40 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 41 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 42 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 43 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 44 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 45 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 46 = true := by
  decide +kernel

private theorem sixTurnRecordGroup5Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 47 = true := by
  decide +kernel

theorem sixTurnRecordGroup5_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 5 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup5Block0_checked
  · exact sixTurnRecordGroup5Block1_checked
  · exact sixTurnRecordGroup5Block2_checked
  · exact sixTurnRecordGroup5Block3_checked
  · exact sixTurnRecordGroup5Block4_checked
  · exact sixTurnRecordGroup5Block5_checked
  · exact sixTurnRecordGroup5Block6_checked
  · exact sixTurnRecordGroup5Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
