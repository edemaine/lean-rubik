module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage20_checked : checkAHNHNAEntryPage 20 = true := by
  decide +kernel

theorem ahnhnaEntryPage21_checked : checkAHNHNAEntryPage 21 = true := by
  decide +kernel

theorem ahnhnaEntryPage22_checked : checkAHNHNAEntryPage 22 = true := by
  decide +kernel

theorem ahnhnaEntryPage23_checked : checkAHNHNAEntryPage 23 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
