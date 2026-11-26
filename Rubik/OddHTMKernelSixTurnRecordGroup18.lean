module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup18Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 144 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 145 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 146 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 147 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 148 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 149 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 150 = true := by
  decide +kernel

private theorem sixTurnRecordGroup18Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 151 = true := by
  decide +kernel

theorem sixTurnRecordGroup18_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 18 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup18Block0_checked
  · exact sixTurnRecordGroup18Block1_checked
  · exact sixTurnRecordGroup18Block2_checked
  · exact sixTurnRecordGroup18Block3_checked
  · exact sixTurnRecordGroup18Block4_checked
  · exact sixTurnRecordGroup18Block5_checked
  · exact sixTurnRecordGroup18Block6_checked
  · exact sixTurnRecordGroup18Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
