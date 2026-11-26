module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup147Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1176 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1177 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1178 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1179 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1180 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1181 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1182 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup147Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1183 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup147_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 147 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup147Block0_checked
  · exact sixTurnRecordGroup147Block1_checked
  · exact sixTurnRecordGroup147Block2_checked
  · exact sixTurnRecordGroup147Block3_checked
  · exact sixTurnRecordGroup147Block4_checked
  · exact sixTurnRecordGroup147Block5_checked
  · exact sixTurnRecordGroup147Block6_checked
  · exact sixTurnRecordGroup147Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
