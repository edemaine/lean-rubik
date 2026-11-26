module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup133Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1064 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1065 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1066 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1067 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1068 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1069 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1070 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup133Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1071 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup133_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 133 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup133Block0_checked
  · exact sixTurnRecordGroup133Block1_checked
  · exact sixTurnRecordGroup133Block2_checked
  · exact sixTurnRecordGroup133Block3_checked
  · exact sixTurnRecordGroup133Block4_checked
  · exact sixTurnRecordGroup133Block5_checked
  · exact sixTurnRecordGroup133Block6_checked
  · exact sixTurnRecordGroup133Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
