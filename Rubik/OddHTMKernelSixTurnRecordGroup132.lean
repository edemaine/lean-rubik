module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup132Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1056 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1057 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1058 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1059 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1060 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1061 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1062 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup132Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1063 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup132_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 132 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup132Block0_checked
  · exact sixTurnRecordGroup132Block1_checked
  · exact sixTurnRecordGroup132Block2_checked
  · exact sixTurnRecordGroup132Block3_checked
  · exact sixTurnRecordGroup132Block4_checked
  · exact sixTurnRecordGroup132Block5_checked
  · exact sixTurnRecordGroup132Block6_checked
  · exact sixTurnRecordGroup132Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
