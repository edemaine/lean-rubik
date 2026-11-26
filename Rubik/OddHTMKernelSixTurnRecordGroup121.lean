module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup121Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 968 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 969 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 970 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 971 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 972 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 973 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 974 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup121Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 975 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup121_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 121 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup121Block0_checked
  · exact sixTurnRecordGroup121Block1_checked
  · exact sixTurnRecordGroup121Block2_checked
  · exact sixTurnRecordGroup121Block3_checked
  · exact sixTurnRecordGroup121Block4_checked
  · exact sixTurnRecordGroup121Block5_checked
  · exact sixTurnRecordGroup121Block6_checked
  · exact sixTurnRecordGroup121Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
