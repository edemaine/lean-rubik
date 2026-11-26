module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup144Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1152 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1153 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1154 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1155 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1156 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1157 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1158 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup144Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1159 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup144_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 144 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup144Block0_checked
  · exact sixTurnRecordGroup144Block1_checked
  · exact sixTurnRecordGroup144Block2_checked
  · exact sixTurnRecordGroup144Block3_checked
  · exact sixTurnRecordGroup144Block4_checked
  · exact sixTurnRecordGroup144Block5_checked
  · exact sixTurnRecordGroup144Block6_checked
  · exact sixTurnRecordGroup144Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
