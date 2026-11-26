module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup143Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1144 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1145 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1146 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1147 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1148 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1149 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1150 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup143Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1151 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup143_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 143 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup143Block0_checked
  · exact sixTurnRecordGroup143Block1_checked
  · exact sixTurnRecordGroup143Block2_checked
  · exact sixTurnRecordGroup143Block3_checked
  · exact sixTurnRecordGroup143Block4_checked
  · exact sixTurnRecordGroup143Block5_checked
  · exact sixTurnRecordGroup143Block6_checked
  · exact sixTurnRecordGroup143Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
