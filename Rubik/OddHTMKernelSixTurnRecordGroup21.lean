module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup21Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 168 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 169 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 170 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 171 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 172 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 173 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 174 = true := by
  decide +kernel

private theorem sixTurnRecordGroup21Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 175 = true := by
  decide +kernel

theorem sixTurnRecordGroup21_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 21 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup21Block0_checked
  · exact sixTurnRecordGroup21Block1_checked
  · exact sixTurnRecordGroup21Block2_checked
  · exact sixTurnRecordGroup21Block3_checked
  · exact sixTurnRecordGroup21Block4_checked
  · exact sixTurnRecordGroup21Block5_checked
  · exact sixTurnRecordGroup21Block6_checked
  · exact sixTurnRecordGroup21Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
