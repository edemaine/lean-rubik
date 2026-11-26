module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup131Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1048 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1049 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1050 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1051 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1052 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1053 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1054 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup131Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1055 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup131_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 131 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup131Block0_checked
  · exact sixTurnRecordGroup131Block1_checked
  · exact sixTurnRecordGroup131Block2_checked
  · exact sixTurnRecordGroup131Block3_checked
  · exact sixTurnRecordGroup131Block4_checked
  · exact sixTurnRecordGroup131Block5_checked
  · exact sixTurnRecordGroup131Block6_checked
  · exact sixTurnRecordGroup131Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
