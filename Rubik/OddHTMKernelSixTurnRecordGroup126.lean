module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup126Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1008 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1009 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1010 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1011 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1012 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1013 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1014 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup126Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1015 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup126_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 126 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup126Block0_checked
  · exact sixTurnRecordGroup126Block1_checked
  · exact sixTurnRecordGroup126Block2_checked
  · exact sixTurnRecordGroup126Block3_checked
  · exact sixTurnRecordGroup126Block4_checked
  · exact sixTurnRecordGroup126Block5_checked
  · exact sixTurnRecordGroup126Block6_checked
  · exact sixTurnRecordGroup126Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
