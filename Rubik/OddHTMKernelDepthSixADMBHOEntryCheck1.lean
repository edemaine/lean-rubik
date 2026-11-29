module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage4_checked : checkADMBHOEntryPage 4 = true := by
  decide +kernel

theorem admbhoEntryPage5_checked : checkADMBHOEntryPage 5 = true := by
  decide +kernel

theorem admbhoEntryPage6_checked : checkADMBHOEntryPage 6 = true := by
  decide +kernel

theorem admbhoEntryPage7_checked : checkADMBHOEntryPage 7 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
