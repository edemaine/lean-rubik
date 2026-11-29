module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage8_checked : checkADMBHOEntryPage 8 = true := by
  decide +kernel

theorem admbhoEntryPage9_checked : checkADMBHOEntryPage 9 = true := by
  decide +kernel

theorem admbhoEntryPage10_checked : checkADMBHOEntryPage 10 = true := by
  decide +kernel

theorem admbhoEntryPage11_checked : checkADMBHOEntryPage 11 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
