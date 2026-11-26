module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem mhkebpEightTurnEntryPage8_checked : checkMHKEBPEightTurnEntryPage 8 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage9_checked : checkMHKEBPEightTurnEntryPage 9 = true := by
  decide +kernel

theorem mhkebpEightTurnEntryPage10_checked : checkMHKEBPEightTurnEntryPage 10 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
