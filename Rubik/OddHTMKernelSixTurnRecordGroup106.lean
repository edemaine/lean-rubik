module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup106Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 848 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 849 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 850 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 851 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 852 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 853 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 854 = true := by
  decide +kernel

private theorem sixTurnRecordGroup106Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 855 = true := by
  decide +kernel

theorem sixTurnRecordGroup106_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 106 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup106Block0_checked
  · exact sixTurnRecordGroup106Block1_checked
  · exact sixTurnRecordGroup106Block2_checked
  · exact sixTurnRecordGroup106Block3_checked
  · exact sixTurnRecordGroup106Block4_checked
  · exact sixTurnRecordGroup106Block5_checked
  · exact sixTurnRecordGroup106Block6_checked
  · exact sixTurnRecordGroup106Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
