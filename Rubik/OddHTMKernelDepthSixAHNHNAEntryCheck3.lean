module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage12_checked : checkAHNHNAEntryPage 12 = true := by
  decide +kernel

theorem ahnhnaEntryPage13_checked : checkAHNHNAEntryPage 13 = true := by
  decide +kernel

theorem ahnhnaEntryPage14_checked : checkAHNHNAEntryPage 14 = true := by
  decide +kernel

theorem ahnhnaEntryPage15_checked : checkAHNHNAEntryPage 15 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
