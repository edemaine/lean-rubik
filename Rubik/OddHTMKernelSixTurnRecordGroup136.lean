module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup136Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1088 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1089 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1090 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1091 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1092 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1093 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1094 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup136Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1095 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup136_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 136 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup136Block0_checked
  · exact sixTurnRecordGroup136Block1_checked
  · exact sixTurnRecordGroup136Block2_checked
  · exact sixTurnRecordGroup136Block3_checked
  · exact sixTurnRecordGroup136Block4_checked
  · exact sixTurnRecordGroup136Block5_checked
  · exact sixTurnRecordGroup136Block6_checked
  · exact sixTurnRecordGroup136Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
