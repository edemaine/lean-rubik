module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup99Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 792 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 793 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 794 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 795 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 796 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 797 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 798 = true := by
  decide +kernel

private theorem sixTurnRecordGroup99Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 799 = true := by
  decide +kernel

theorem sixTurnRecordGroup99_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 99 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup99Block0_checked
  · exact sixTurnRecordGroup99Block1_checked
  · exact sixTurnRecordGroup99Block2_checked
  · exact sixTurnRecordGroup99Block3_checked
  · exact sixTurnRecordGroup99Block4_checked
  · exact sixTurnRecordGroup99Block5_checked
  · exact sixTurnRecordGroup99Block6_checked
  · exact sixTurnRecordGroup99Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
