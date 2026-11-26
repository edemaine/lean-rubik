module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem mhkebpEightTurnEntryPage0_checked : checkMHKEBPEightTurnEntryPage 0 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage1_checked : checkMHKEBPEightTurnEntryPage 1 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage2_checked : checkMHKEBPEightTurnEntryPage 2 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage3_checked : checkMHKEBPEightTurnEntryPage 3 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
