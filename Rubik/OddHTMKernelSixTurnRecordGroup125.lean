module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup125Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1000 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1001 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1002 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1003 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1004 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1005 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1006 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup125Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1007 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup125_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 125 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup125Block0_checked
  · exact sixTurnRecordGroup125Block1_checked
  · exact sixTurnRecordGroup125Block2_checked
  · exact sixTurnRecordGroup125Block3_checked
  · exact sixTurnRecordGroup125Block4_checked
  · exact sixTurnRecordGroup125Block5_checked
  · exact sixTurnRecordGroup125Block6_checked
  · exact sixTurnRecordGroup125Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
