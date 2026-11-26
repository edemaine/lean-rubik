module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage0_checked : checkAHNHNAEntryPage 0 = true := by
  decide +kernel

theorem ahnhnaEntryPage1_checked : checkAHNHNAEntryPage 1 = true := by
  decide +kernel

theorem ahnhnaEntryPage2_checked : checkAHNHNAEntryPage 2 = true := by
  decide +kernel

theorem ahnhnaEntryPage3_checked : checkAHNHNAEntryPage 3 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
