module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage16_checked : checkADMBHOEntryPage 16 = true := by
  decide +kernel

theorem admbhoEntryPage17_checked : checkADMBHOEntryPage 17 = true := by
  decide +kernel

theorem admbhoEntryPage18_checked : checkADMBHOEntryPage 18 = true := by
  decide +kernel

theorem admbhoEntryPage19_checked : checkADMBHOEntryPage 19 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
