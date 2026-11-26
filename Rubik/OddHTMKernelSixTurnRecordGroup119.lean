module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup119Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 952 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 953 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 954 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 955 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 956 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 957 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 958 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup119Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 959 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup119_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 119 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup119Block0_checked
  · exact sixTurnRecordGroup119Block1_checked
  · exact sixTurnRecordGroup119Block2_checked
  · exact sixTurnRecordGroup119Block3_checked
  · exact sixTurnRecordGroup119Block4_checked
  · exact sixTurnRecordGroup119Block5_checked
  · exact sixTurnRecordGroup119Block6_checked
  · exact sixTurnRecordGroup119Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
