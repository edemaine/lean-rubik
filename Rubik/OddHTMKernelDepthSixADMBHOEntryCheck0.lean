module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage0_checked : checkADMBHOEntryPage 0 = true := by
  decide +kernel

theorem admbhoEntryPage1_checked : checkADMBHOEntryPage 1 = true := by
  decide +kernel

theorem admbhoEntryPage2_checked : checkADMBHOEntryPage 2 = true := by
  decide +kernel

theorem admbhoEntryPage3_checked : checkADMBHOEntryPage 3 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
