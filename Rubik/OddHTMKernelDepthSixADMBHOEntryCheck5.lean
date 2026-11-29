module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admbhoEntryPage20_checked : checkADMBHOEntryPage 20 = true := by
  decide +kernel

theorem admbhoEntryPage21_checked : checkADMBHOEntryPage 21 = true := by
  decide +kernel

theorem admbhoEntryPage22_checked : checkADMBHOEntryPage 22 = true := by
  decide +kernel

theorem admbhoEntryPage23_checked : checkADMBHOEntryPage 23 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
