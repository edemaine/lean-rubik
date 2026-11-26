module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup138Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1104 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1105 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1106 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1107 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1108 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1109 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1110 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup138Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1111 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup138_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 138 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup138Block0_checked
  · exact sixTurnRecordGroup138Block1_checked
  · exact sixTurnRecordGroup138Block2_checked
  · exact sixTurnRecordGroup138Block3_checked
  · exact sixTurnRecordGroup138Block4_checked
  · exact sixTurnRecordGroup138Block5_checked
  · exact sixTurnRecordGroup138Block6_checked
  · exact sixTurnRecordGroup138Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
