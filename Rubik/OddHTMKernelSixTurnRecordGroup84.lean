module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup84Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 672 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 673 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 674 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 675 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 676 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 677 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 678 = true := by
  decide +kernel

private theorem sixTurnRecordGroup84Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 679 = true := by
  decide +kernel

theorem sixTurnRecordGroup84_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 84 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup84Block0_checked
  · exact sixTurnRecordGroup84Block1_checked
  · exact sixTurnRecordGroup84Block2_checked
  · exact sixTurnRecordGroup84Block3_checked
  · exact sixTurnRecordGroup84Block4_checked
  · exact sixTurnRecordGroup84Block5_checked
  · exact sixTurnRecordGroup84Block6_checked
  · exact sixTurnRecordGroup84Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
