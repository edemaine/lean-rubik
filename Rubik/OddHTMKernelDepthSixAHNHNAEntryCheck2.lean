module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage8_checked : checkAHNHNAEntryPage 8 = true := by
  decide +kernel

theorem ahnhnaEntryPage9_checked : checkAHNHNAEntryPage 9 = true := by
  decide +kernel

theorem ahnhnaEntryPage10_checked : checkAHNHNAEntryPage 10 = true := by
  decide +kernel

theorem ahnhnaEntryPage11_checked : checkAHNHNAEntryPage 11 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
