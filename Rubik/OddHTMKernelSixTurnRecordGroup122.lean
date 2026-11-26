module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup122Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 976 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 977 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 978 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 979 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 980 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 981 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 982 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup122Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 983 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup122_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 122 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup122Block0_checked
  · exact sixTurnRecordGroup122Block1_checked
  · exact sixTurnRecordGroup122Block2_checked
  · exact sixTurnRecordGroup122Block3_checked
  · exact sixTurnRecordGroup122Block4_checked
  · exact sixTurnRecordGroup122Block5_checked
  · exact sixTurnRecordGroup122Block6_checked
  · exact sixTurnRecordGroup122Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
