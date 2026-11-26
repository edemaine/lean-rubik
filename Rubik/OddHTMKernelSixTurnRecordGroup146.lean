module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup146Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1168 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1169 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1170 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1171 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1172 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1173 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1174 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup146Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1175 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup146_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 146 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup146Block0_checked
  · exact sixTurnRecordGroup146Block1_checked
  · exact sixTurnRecordGroup146Block2_checked
  · exact sixTurnRecordGroup146Block3_checked
  · exact sixTurnRecordGroup146Block4_checked
  · exact sixTurnRecordGroup146Block5_checked
  · exact sixTurnRecordGroup146Block6_checked
  · exact sixTurnRecordGroup146Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
