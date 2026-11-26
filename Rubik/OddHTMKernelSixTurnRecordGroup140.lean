module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup140Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1120 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1121 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1122 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1123 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1124 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1125 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1126 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup140Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1127 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup140_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 140 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup140Block0_checked
  · exact sixTurnRecordGroup140Block1_checked
  · exact sixTurnRecordGroup140Block2_checked
  · exact sixTurnRecordGroup140Block3_checked
  · exact sixTurnRecordGroup140Block4_checked
  · exact sixTurnRecordGroup140Block5_checked
  · exact sixTurnRecordGroup140Block6_checked
  · exact sixTurnRecordGroup140Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
