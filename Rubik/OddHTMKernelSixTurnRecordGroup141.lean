module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup141Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1128 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1129 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1130 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1131 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1132 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1133 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1134 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup141Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1135 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup141_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 141 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup141Block0_checked
  · exact sixTurnRecordGroup141Block1_checked
  · exact sixTurnRecordGroup141Block2_checked
  · exact sixTurnRecordGroup141Block3_checked
  · exact sixTurnRecordGroup141Block4_checked
  · exact sixTurnRecordGroup141Block5_checked
  · exact sixTurnRecordGroup141Block6_checked
  · exact sixTurnRecordGroup141Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
