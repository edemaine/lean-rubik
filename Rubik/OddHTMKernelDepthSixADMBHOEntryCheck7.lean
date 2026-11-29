module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage28_checked : checkADMBHOEntryPage 28 = true := by
  decide +kernel

theorem admbhoEntryPage29_checked : checkADMBHOEntryPage 29 = true := by
  decide +kernel

theorem admbhoEntryPage30_checked : checkADMBHOEntryPage 30 = true := by
  decide +kernel

theorem admbhoEntryPage31_checked : checkADMBHOEntryPage 31 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
