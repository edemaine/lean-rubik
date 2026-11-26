module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup107Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 856 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 857 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 858 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 859 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 860 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 861 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 862 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup107Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 863 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup107_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 107 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup107Block0_checked
  · exact sixTurnRecordGroup107Block1_checked
  · exact sixTurnRecordGroup107Block2_checked
  · exact sixTurnRecordGroup107Block3_checked
  · exact sixTurnRecordGroup107Block4_checked
  · exact sixTurnRecordGroup107Block5_checked
  · exact sixTurnRecordGroup107Block6_checked
  · exact sixTurnRecordGroup107Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
