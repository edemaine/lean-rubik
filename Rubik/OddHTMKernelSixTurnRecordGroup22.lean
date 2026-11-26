module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup22Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 176 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 177 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 178 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 179 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 180 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 181 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 182 = true := by
  decide +kernel

private theorem sixTurnRecordGroup22Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 183 = true := by
  decide +kernel

theorem sixTurnRecordGroup22_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 22 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup22Block0_checked
  · exact sixTurnRecordGroup22Block1_checked
  · exact sixTurnRecordGroup22Block2_checked
  · exact sixTurnRecordGroup22Block3_checked
  · exact sixTurnRecordGroup22Block4_checked
  · exact sixTurnRecordGroup22Block5_checked
  · exact sixTurnRecordGroup22Block6_checked
  · exact sixTurnRecordGroup22Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
