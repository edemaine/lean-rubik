module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage4_checked : checkAHNHNAEntryPage 4 = true := by
  decide +kernel

theorem ahnhnaEntryPage5_checked : checkAHNHNAEntryPage 5 = true := by
  decide +kernel

theorem ahnhnaEntryPage6_checked : checkAHNHNAEntryPage 6 = true := by
  decide +kernel

theorem ahnhnaEntryPage7_checked : checkAHNHNAEntryPage 7 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
