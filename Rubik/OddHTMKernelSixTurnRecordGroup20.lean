module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup20Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 160 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 161 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 162 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 163 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 164 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 165 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 166 = true := by
  decide +kernel

private theorem sixTurnRecordGroup20Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 167 = true := by
  decide +kernel

theorem sixTurnRecordGroup20_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 20 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup20Block0_checked
  · exact sixTurnRecordGroup20Block1_checked
  · exact sixTurnRecordGroup20Block2_checked
  · exact sixTurnRecordGroup20Block3_checked
  · exact sixTurnRecordGroup20Block4_checked
  · exact sixTurnRecordGroup20Block5_checked
  · exact sixTurnRecordGroup20Block6_checked
  · exact sixTurnRecordGroup20Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
