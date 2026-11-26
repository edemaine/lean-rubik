module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup118Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 944 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 945 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 946 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 947 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 948 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 949 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 950 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup118Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 951 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup118_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 118 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup118Block0_checked
  · exact sixTurnRecordGroup118Block1_checked
  · exact sixTurnRecordGroup118Block2_checked
  · exact sixTurnRecordGroup118Block3_checked
  · exact sixTurnRecordGroup118Block4_checked
  · exact sixTurnRecordGroup118Block5_checked
  · exact sixTurnRecordGroup118Block6_checked
  · exact sixTurnRecordGroup118Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
