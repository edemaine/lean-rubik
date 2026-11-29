module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage12_checked : checkADMBHOEntryPage 12 = true := by
  decide +kernel

theorem admbhoEntryPage13_checked : checkADMBHOEntryPage 13 = true := by
  decide +kernel

theorem admbhoEntryPage14_checked : checkADMBHOEntryPage 14 = true := by
  decide +kernel

theorem admbhoEntryPage15_checked : checkADMBHOEntryPage 15 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
