module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup135Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1080 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1081 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1082 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1083 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1084 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1085 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1086 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup135Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1087 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup135_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 135 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup135Block0_checked
  · exact sixTurnRecordGroup135Block1_checked
  · exact sixTurnRecordGroup135Block2_checked
  · exact sixTurnRecordGroup135Block3_checked
  · exact sixTurnRecordGroup135Block4_checked
  · exact sixTurnRecordGroup135Block5_checked
  · exact sixTurnRecordGroup135Block6_checked
  · exact sixTurnRecordGroup135Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
