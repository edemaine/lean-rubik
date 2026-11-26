module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup130Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1040 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1041 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1042 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1043 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1044 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1045 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1046 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup130Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1047 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup130_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 130 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup130Block0_checked
  · exact sixTurnRecordGroup130Block1_checked
  · exact sixTurnRecordGroup130Block2_checked
  · exact sixTurnRecordGroup130Block3_checked
  · exact sixTurnRecordGroup130Block4_checked
  · exact sixTurnRecordGroup130Block5_checked
  · exact sixTurnRecordGroup130Block6_checked
  · exact sixTurnRecordGroup130Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
