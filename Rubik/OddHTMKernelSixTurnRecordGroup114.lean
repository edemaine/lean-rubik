module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup114Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 912 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 913 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 914 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 915 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 916 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 917 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 918 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup114Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 919 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup114_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 114 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup114Block0_checked
  · exact sixTurnRecordGroup114Block1_checked
  · exact sixTurnRecordGroup114Block2_checked
  · exact sixTurnRecordGroup114Block3_checked
  · exact sixTurnRecordGroup114Block4_checked
  · exact sixTurnRecordGroup114Block5_checked
  · exact sixTurnRecordGroup114Block6_checked
  · exact sixTurnRecordGroup114Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
