module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup117Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 936 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 937 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 938 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 939 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 940 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 941 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 942 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup117Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 943 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup117_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 117 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup117Block0_checked
  · exact sixTurnRecordGroup117Block1_checked
  · exact sixTurnRecordGroup117Block2_checked
  · exact sixTurnRecordGroup117Block3_checked
  · exact sixTurnRecordGroup117Block4_checked
  · exact sixTurnRecordGroup117Block5_checked
  · exact sixTurnRecordGroup117Block6_checked
  · exact sixTurnRecordGroup117Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
