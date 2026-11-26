module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup76Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 608 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 609 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 610 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 611 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 612 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 613 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 614 = true := by
  decide +kernel

private theorem sixTurnRecordGroup76Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 615 = true := by
  decide +kernel

theorem sixTurnRecordGroup76_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 76 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup76Block0_checked
  · exact sixTurnRecordGroup76Block1_checked
  · exact sixTurnRecordGroup76Block2_checked
  · exact sixTurnRecordGroup76Block3_checked
  · exact sixTurnRecordGroup76Block4_checked
  · exact sixTurnRecordGroup76Block5_checked
  · exact sixTurnRecordGroup76Block6_checked
  · exact sixTurnRecordGroup76Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
