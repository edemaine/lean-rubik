module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sixTurnRecordGroup32Block0_checked :
    checkFinSlice checkSixTurnRosterRecord 24 256 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block1_checked :
    checkFinSlice checkSixTurnRosterRecord 24 257 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block2_checked :
    checkFinSlice checkSixTurnRosterRecord 24 258 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block3_checked :
    checkFinSlice checkSixTurnRosterRecord 24 259 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block4_checked :
    checkFinSlice checkSixTurnRosterRecord 24 260 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block5_checked :
    checkFinSlice checkSixTurnRosterRecord 24 261 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block6_checked :
    checkFinSlice checkSixTurnRosterRecord 24 262 = true := by
  decide +kernel

private theorem sixTurnRecordGroup32Block7_checked :
    checkFinSlice checkSixTurnRosterRecord 24 263 = true := by
  decide +kernel

theorem sixTurnRecordGroup32_checked (slice : Fin 8) :
    checkFinSlice checkSixTurnRosterRecord 24 (8 * 32 + slice.val) = true := by
  fin_cases slice
  · exact sixTurnRecordGroup32Block0_checked
  · exact sixTurnRecordGroup32Block1_checked
  · exact sixTurnRecordGroup32Block2_checked
  · exact sixTurnRecordGroup32Block3_checked
  · exact sixTurnRecordGroup32Block4_checked
  · exact sixTurnRecordGroup32Block5_checked
  · exact sixTurnRecordGroup32Block6_checked
  · exact sixTurnRecordGroup32Block7_checked

end Rubik.Cube.Odd.HTM.KernelCover
