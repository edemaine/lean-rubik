module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup105Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 840 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 841 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 842 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 843 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 844 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 845 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 846 = true := by
  decide +kernel

private theorem sixTurnRecordGroup105Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 847 = true := by
  decide +kernel

theorem sixTurnRecordGroup105_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 105 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup105Block0_checked
  · exact sixTurnRecordGroup105Block1_checked
  · exact sixTurnRecordGroup105Block2_checked
  · exact sixTurnRecordGroup105Block3_checked
  · exact sixTurnRecordGroup105Block4_checked
  · exact sixTurnRecordGroup105Block5_checked
  · exact sixTurnRecordGroup105Block6_checked
  · exact sixTurnRecordGroup105Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
