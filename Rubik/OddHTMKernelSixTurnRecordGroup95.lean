module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup95Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 760 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 761 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 762 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 763 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 764 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 765 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 766 = true := by
  decide +kernel

private theorem sixTurnRecordGroup95Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 767 = true := by
  decide +kernel

theorem sixTurnRecordGroup95_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 95 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup95Block0_checked
  · exact sixTurnRecordGroup95Block1_checked
  · exact sixTurnRecordGroup95Block2_checked
  · exact sixTurnRecordGroup95Block3_checked
  · exact sixTurnRecordGroup95Block4_checked
  · exact sixTurnRecordGroup95Block5_checked
  · exact sixTurnRecordGroup95Block6_checked
  · exact sixTurnRecordGroup95Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
