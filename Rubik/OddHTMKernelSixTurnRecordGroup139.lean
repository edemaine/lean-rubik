module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup139Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1112 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1113 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1114 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1115 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1116 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1117 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1118 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup139Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1119 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup139_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 139 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup139Block0_checked
  · exact sixTurnRecordGroup139Block1_checked
  · exact sixTurnRecordGroup139Block2_checked
  · exact sixTurnRecordGroup139Block3_checked
  · exact sixTurnRecordGroup139Block4_checked
  · exact sixTurnRecordGroup139Block5_checked
  · exact sixTurnRecordGroup139Block6_checked
  · exact sixTurnRecordGroup139Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
