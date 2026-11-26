module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup142Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1136 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1137 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1138 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1139 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1140 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1141 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1142 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup142Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1143 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup142_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 142 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup142Block0_checked
  · exact sixTurnRecordGroup142Block1_checked
  · exact sixTurnRecordGroup142Block2_checked
  · exact sixTurnRecordGroup142Block3_checked
  · exact sixTurnRecordGroup142Block4_checked
  · exact sixTurnRecordGroup142Block5_checked
  · exact sixTurnRecordGroup142Block6_checked
  · exact sixTurnRecordGroup142Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
