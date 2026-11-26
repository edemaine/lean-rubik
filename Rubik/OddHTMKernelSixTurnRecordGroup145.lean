module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup145Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1160 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1161 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1162 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1163 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1164 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1165 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1166 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup145Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1167 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup145_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 145 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup145Block0_checked
  · exact sixTurnRecordGroup145Block1_checked
  · exact sixTurnRecordGroup145Block2_checked
  · exact sixTurnRecordGroup145Block3_checked
  · exact sixTurnRecordGroup145Block4_checked
  · exact sixTurnRecordGroup145Block5_checked
  · exact sixTurnRecordGroup145Block6_checked
  · exact sixTurnRecordGroup145Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
