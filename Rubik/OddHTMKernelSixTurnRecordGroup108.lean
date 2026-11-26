module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup108Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 864 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 865 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 866 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 867 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 868 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 869 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 870 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup108Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 871 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup108_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 108 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup108Block0_checked
  · exact sixTurnRecordGroup108Block1_checked
  · exact sixTurnRecordGroup108Block2_checked
  · exact sixTurnRecordGroup108Block3_checked
  · exact sixTurnRecordGroup108Block4_checked
  · exact sixTurnRecordGroup108Block5_checked
  · exact sixTurnRecordGroup108Block6_checked
  · exact sixTurnRecordGroup108Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
