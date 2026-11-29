module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage24_checked : checkADMBHOEntryPage 24 = true := by
  decide +kernel

theorem admbhoEntryPage25_checked : checkADMBHOEntryPage 25 = true := by
  decide +kernel

theorem admbhoEntryPage26_checked : checkADMBHOEntryPage 26 = true := by
  decide +kernel

theorem admbhoEntryPage27_checked : checkADMBHOEntryPage 27 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
