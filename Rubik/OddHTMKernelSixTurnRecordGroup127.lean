module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup127Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1016 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1017 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1018 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1019 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1020 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1021 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1022 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup127Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 1023 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup127_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 127 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup127Block0_checked
  · exact sixTurnRecordGroup127Block1_checked
  · exact sixTurnRecordGroup127Block2_checked
  · exact sixTurnRecordGroup127Block3_checked
  · exact sixTurnRecordGroup127Block4_checked
  · exact sixTurnRecordGroup127Block5_checked
  · exact sixTurnRecordGroup127Block6_checked
  · exact sixTurnRecordGroup127Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
