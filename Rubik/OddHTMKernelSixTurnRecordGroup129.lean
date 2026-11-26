module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup129Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1032 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1033 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1034 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1035 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1036 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1037 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1038 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup129Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1039 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup129_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 129 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup129Block0_checked
  · exact sixTurnRecordGroup129Block1_checked
  · exact sixTurnRecordGroup129Block2_checked
  · exact sixTurnRecordGroup129Block3_checked
  · exact sixTurnRecordGroup129Block4_checked
  · exact sixTurnRecordGroup129Block5_checked
  · exact sixTurnRecordGroup129Block6_checked
  · exact sixTurnRecordGroup129Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
