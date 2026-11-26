module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup88Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 704 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 705 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 706 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 707 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 708 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 709 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 710 = true := by
  decide +kernel

private theorem sixTurnRecordGroup88Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 711 = true := by
  decide +kernel

theorem sixTurnRecordGroup88_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 88 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup88Block0_checked
  · exact sixTurnRecordGroup88Block1_checked
  · exact sixTurnRecordGroup88Block2_checked
  · exact sixTurnRecordGroup88Block3_checked
  · exact sixTurnRecordGroup88Block4_checked
  · exact sixTurnRecordGroup88Block5_checked
  · exact sixTurnRecordGroup88Block6_checked
  · exact sixTurnRecordGroup88Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
