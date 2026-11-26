module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup104Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 832 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 833 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 834 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 835 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 836 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 837 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 838 = true := by
  decide +kernel

private theorem sixTurnRecordGroup104Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 839 = true := by
  decide +kernel

theorem sixTurnRecordGroup104_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 104 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup104Block0_checked
  · exact sixTurnRecordGroup104Block1_checked
  · exact sixTurnRecordGroup104Block2_checked
  · exact sixTurnRecordGroup104Block3_checked
  · exact sixTurnRecordGroup104Block4_checked
  · exact sixTurnRecordGroup104Block5_checked
  · exact sixTurnRecordGroup104Block6_checked
  · exact sixTurnRecordGroup104Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
