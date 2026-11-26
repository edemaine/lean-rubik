module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup112Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 896 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 897 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 898 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 899 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 900 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 901 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 902 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup112Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 903 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup112_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 112 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup112Block0_checked
  · exact sixTurnRecordGroup112Block1_checked
  · exact sixTurnRecordGroup112Block2_checked
  · exact sixTurnRecordGroup112Block3_checked
  · exact sixTurnRecordGroup112Block4_checked
  · exact sixTurnRecordGroup112Block5_checked
  · exact sixTurnRecordGroup112Block6_checked
  · exact sixTurnRecordGroup112Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
