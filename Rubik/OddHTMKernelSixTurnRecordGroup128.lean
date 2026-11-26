module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup128Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1024 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1025 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1026 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1027 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1028 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1029 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1030 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup128Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1031 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup128_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 128 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup128Block0_checked
  · exact sixTurnRecordGroup128Block1_checked
  · exact sixTurnRecordGroup128Block2_checked
  · exact sixTurnRecordGroup128Block3_checked
  · exact sixTurnRecordGroup128Block4_checked
  · exact sixTurnRecordGroup128Block5_checked
  · exact sixTurnRecordGroup128Block6_checked
  · exact sixTurnRecordGroup128Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
