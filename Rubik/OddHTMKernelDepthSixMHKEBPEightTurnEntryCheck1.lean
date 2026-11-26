module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem mhkebpEightTurnEntryPage4_checked : checkMHKEBPEightTurnEntryPage 4 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage5_checked : checkMHKEBPEightTurnEntryPage 5 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage6_checked : checkMHKEBPEightTurnEntryPage 6 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage7_checked : checkMHKEBPEightTurnEntryPage 7 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
