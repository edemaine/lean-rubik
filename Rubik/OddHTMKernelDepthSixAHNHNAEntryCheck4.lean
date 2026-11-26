module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryData

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

set_option maxHeartbeats 0
set_option Elab.async false

theorem ahnhnaEntryPage16_checked : checkAHNHNAEntryPage 16 = true := by
  decide +kernel

theorem ahnhnaEntryPage17_checked : checkAHNHNAEntryPage 17 = true := by
  decide +kernel

theorem ahnhnaEntryPage18_checked : checkAHNHNAEntryPage 18 = true := by
  decide +kernel

theorem ahnhnaEntryPage19_checked : checkAHNHNAEntryPage 19 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
