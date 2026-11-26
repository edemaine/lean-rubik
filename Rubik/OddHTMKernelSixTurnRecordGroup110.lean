module

public import Rubik.OddHTMKernelRosterEdgeMemo
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup110Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 880 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 881 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 882 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 883 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 884 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 885 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 886 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

private theorem sixTurnRecordGroup110Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 887 = true := by
  rw [← checkMemoSixTurnRecordSlice_eq]
  decide +kernel

theorem sixTurnRecordGroup110_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 110 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup110Block0_checked
  · exact sixTurnRecordGroup110Block1_checked
  · exact sixTurnRecordGroup110Block2_checked
  · exact sixTurnRecordGroup110Block3_checked
  · exact sixTurnRecordGroup110Block4_checked
  · exact sixTurnRecordGroup110Block5_checked
  · exact sixTurnRecordGroup110Block6_checked
  · exact sixTurnRecordGroup110Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
