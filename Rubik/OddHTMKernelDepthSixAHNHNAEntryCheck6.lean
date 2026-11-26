module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage24_checked : checkAHNHNAEntryPage 24 = true := by
  decide +kernel

theorem ahnhnaEntryPage25_checked : checkAHNHNAEntryPage 25 = true := by
  decide +kernel

theorem ahnhnaEntryPage26_checked : checkAHNHNAEntryPage 26 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
