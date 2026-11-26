module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup85Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 680 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 681 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 682 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 683 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 684 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 685 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 686 = true := by
  decide +kernel

private theorem sixTurnRecordGroup85Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 687 = true := by
  decide +kernel

theorem sixTurnRecordGroup85_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 85 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup85Block0_checked
  · exact sixTurnRecordGroup85Block1_checked
  · exact sixTurnRecordGroup85Block2_checked
  · exact sixTurnRecordGroup85Block3_checked
  · exact sixTurnRecordGroup85Block4_checked
  · exact sixTurnRecordGroup85Block5_checked
  · exact sixTurnRecordGroup85Block6_checked
  · exact sixTurnRecordGroup85Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
