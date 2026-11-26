module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup115Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 920 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 921 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 922 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 923 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 924 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 925 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 926 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup115Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 927 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup115_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 115 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup115Block0_checked
  · exact sixTurnRecordGroup115Block1_checked
  · exact sixTurnRecordGroup115Block2_checked
  · exact sixTurnRecordGroup115Block3_checked
  · exact sixTurnRecordGroup115Block4_checked
  · exact sixTurnRecordGroup115Block5_checked
  · exact sixTurnRecordGroup115Block6_checked
  · exact sixTurnRecordGroup115Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
