module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup120Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 960 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 961 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 962 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 963 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 964 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 965 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 966 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup120Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 967 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup120_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 120 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup120Block0_checked
  · exact sixTurnRecordGroup120Block1_checked
  · exact sixTurnRecordGroup120Block2_checked
  · exact sixTurnRecordGroup120Block3_checked
  · exact sixTurnRecordGroup120Block4_checked
  · exact sixTurnRecordGroup120Block5_checked
  · exact sixTurnRecordGroup120Block6_checked
  · exact sixTurnRecordGroup120Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
