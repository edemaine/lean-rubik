module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup124Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 992 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 993 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 994 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 995 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 996 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 997 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 998 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup124Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 999 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup124_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 124 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup124Block0_checked
  · exact sixTurnRecordGroup124Block1_checked
  · exact sixTurnRecordGroup124Block2_checked
  · exact sixTurnRecordGroup124Block3_checked
  · exact sixTurnRecordGroup124Block4_checked
  · exact sixTurnRecordGroup124Block5_checked
  · exact sixTurnRecordGroup124Block6_checked
  · exact sixTurnRecordGroup124Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
