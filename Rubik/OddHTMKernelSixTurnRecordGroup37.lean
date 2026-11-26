module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup37Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 296 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 297 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 298 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 299 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 300 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 301 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 302 = true := by
  decide +kernel

private theorem sixTurnRecordGroup37Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 303 = true := by
  decide +kernel

theorem sixTurnRecordGroup37_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 37 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup37Block0_checked
  · exact sixTurnRecordGroup37Block1_checked
  · exact sixTurnRecordGroup37Block2_checked
  · exact sixTurnRecordGroup37Block3_checked
  · exact sixTurnRecordGroup37Block4_checked
  · exact sixTurnRecordGroup37Block5_checked
  · exact sixTurnRecordGroup37Block6_checked
  · exact sixTurnRecordGroup37Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
