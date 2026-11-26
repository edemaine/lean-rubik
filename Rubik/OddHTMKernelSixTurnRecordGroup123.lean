module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup123Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 984 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 985 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 986 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 987 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 988 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 989 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 990 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup123Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 991 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup123_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 123 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup123Block0_checked
  · exact sixTurnRecordGroup123Block1_checked
  · exact sixTurnRecordGroup123Block2_checked
  · exact sixTurnRecordGroup123Block3_checked
  · exact sixTurnRecordGroup123Block4_checked
  · exact sixTurnRecordGroup123Block5_checked
  · exact sixTurnRecordGroup123Block6_checked
  · exact sixTurnRecordGroup123Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
