module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup111Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 888 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 889 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 890 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 891 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 892 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 893 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 894 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup111Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 895 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup111_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 111 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup111Block0_checked
  · exact sixTurnRecordGroup111Block1_checked
  · exact sixTurnRecordGroup111Block2_checked
  · exact sixTurnRecordGroup111Block3_checked
  · exact sixTurnRecordGroup111Block4_checked
  · exact sixTurnRecordGroup111Block5_checked
  · exact sixTurnRecordGroup111Block6_checked
  · exact sixTurnRecordGroup111Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
