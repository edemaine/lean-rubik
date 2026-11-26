module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup109Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 872 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 873 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 874 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 875 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 876 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 877 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 878 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup109Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 879 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup109_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 109 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup109Block0_checked
  · exact sixTurnRecordGroup109Block1_checked
  · exact sixTurnRecordGroup109Block2_checked
  · exact sixTurnRecordGroup109Block3_checked
  · exact sixTurnRecordGroup109Block4_checked
  · exact sixTurnRecordGroup109Block5_checked
  · exact sixTurnRecordGroup109Block6_checked
  · exact sixTurnRecordGroup109Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
