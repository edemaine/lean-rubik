module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup137Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1096 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1097 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1098 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1099 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1100 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1101 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1102 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup137Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1103 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup137_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 137 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup137Block0_checked
  · exact sixTurnRecordGroup137Block1_checked
  · exact sixTurnRecordGroup137Block2_checked
  · exact sixTurnRecordGroup137Block3_checked
  · exact sixTurnRecordGroup137Block4_checked
  · exact sixTurnRecordGroup137Block5_checked
  · exact sixTurnRecordGroup137Block6_checked
  · exact sixTurnRecordGroup137Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
