module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup134Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1072 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1073 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1074 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1075 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1076 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1077 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1078 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup134Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1079 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup134_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 134 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup134Block0_checked
  · exact sixTurnRecordGroup134Block1_checked
  · exact sixTurnRecordGroup134Block2_checked
  · exact sixTurnRecordGroup134Block3_checked
  · exact sixTurnRecordGroup134Block4_checked
  · exact sixTurnRecordGroup134Block5_checked
  · exact sixTurnRecordGroup134Block6_checked
  · exact sixTurnRecordGroup134Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
