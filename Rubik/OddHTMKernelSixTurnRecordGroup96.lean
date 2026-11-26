module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup96Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 768 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 769 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 770 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 771 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 772 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 773 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 774 = true := by
  decide +kernel

private theorem sixTurnRecordGroup96Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 775 = true := by
  decide +kernel

theorem sixTurnRecordGroup96_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 96 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup96Block0_checked
  · exact sixTurnRecordGroup96Block1_checked
  · exact sixTurnRecordGroup96Block2_checked
  · exact sixTurnRecordGroup96Block3_checked
  · exact sixTurnRecordGroup96Block4_checked
  · exact sixTurnRecordGroup96Block5_checked
  · exact sixTurnRecordGroup96Block6_checked
  · exact sixTurnRecordGroup96Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
