module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup77Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 616 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 617 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 618 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 619 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 620 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 621 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 622 = true := by
  decide +kernel

private theorem sixTurnRecordGroup77Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 623 = true := by
  decide +kernel

theorem sixTurnRecordGroup77_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 77 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup77Block0_checked
  · exact sixTurnRecordGroup77Block1_checked
  · exact sixTurnRecordGroup77Block2_checked
  · exact sixTurnRecordGroup77Block3_checked
  · exact sixTurnRecordGroup77Block4_checked
  · exact sixTurnRecordGroup77Block5_checked
  · exact sixTurnRecordGroup77Block6_checked
  · exact sixTurnRecordGroup77Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
