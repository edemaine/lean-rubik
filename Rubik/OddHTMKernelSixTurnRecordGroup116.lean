module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup116Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 928 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 929 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 930 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 931 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 932 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 933 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 934 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup116Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 935 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup116_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 116 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup116Block0_checked
  · exact sixTurnRecordGroup116Block1_checked
  · exact sixTurnRecordGroup116Block2_checked
  · exact sixTurnRecordGroup116Block3_checked
  · exact sixTurnRecordGroup116Block4_checked
  · exact sixTurnRecordGroup116Block5_checked
  · exact sixTurnRecordGroup116Block6_checked
  · exact sixTurnRecordGroup116Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
