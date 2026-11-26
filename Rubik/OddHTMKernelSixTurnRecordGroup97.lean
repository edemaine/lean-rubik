module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup97Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 776 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 777 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 778 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 779 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 780 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 781 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 782 = true := by
  decide +kernel

private theorem sixTurnRecordGroup97Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 783 = true := by
  decide +kernel

theorem sixTurnRecordGroup97_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 97 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup97Block0_checked
  · exact sixTurnRecordGroup97Block1_checked
  · exact sixTurnRecordGroup97Block2_checked
  · exact sixTurnRecordGroup97Block3_checked
  · exact sixTurnRecordGroup97Block4_checked
  · exact sixTurnRecordGroup97Block5_checked
  · exact sixTurnRecordGroup97Block6_checked
  · exact sixTurnRecordGroup97Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
