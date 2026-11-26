module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup113Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 904 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 905 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 906 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 907 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 908 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 909 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 910 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup113Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 911 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup113_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 113 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup113Block0_checked
  · exact sixTurnRecordGroup113Block1_checked
  · exact sixTurnRecordGroup113Block2_checked
  · exact sixTurnRecordGroup113Block3_checked
  · exact sixTurnRecordGroup113Block4_checked
  · exact sixTurnRecordGroup113Block5_checked
  · exact sixTurnRecordGroup113Block6_checked
  · exact sixTurnRecordGroup113Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
