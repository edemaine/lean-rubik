module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup103Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 824 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 825 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 826 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 827 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 828 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 829 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 830 = true := by
  decide +kernel

private theorem sixTurnRecordGroup103Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 831 = true := by
  decide +kernel

theorem sixTurnRecordGroup103_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 103 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup103Block0_checked
  · exact sixTurnRecordGroup103Block1_checked
  · exact sixTurnRecordGroup103Block2_checked
  · exact sixTurnRecordGroup103Block3_checked
  · exact sixTurnRecordGroup103Block4_checked
  · exact sixTurnRecordGroup103Block5_checked
  · exact sixTurnRecordGroup103Block6_checked
  · exact sixTurnRecordGroup103Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
