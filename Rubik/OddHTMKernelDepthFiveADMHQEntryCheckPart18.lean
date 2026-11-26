module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry90_checked : (depthFiveADMHQEntry 90).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage90_eq : depthFiveADMHQCornerImage 90 = cornerAdjustmentImages (depthFiveADMHQEntry 90).shift := by
  decide +kernel

theorem depthFiveADMHQEntry91_checked : (depthFiveADMHQEntry 91).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage91_eq : depthFiveADMHQCornerImage 91 = cornerAdjustmentImages (depthFiveADMHQEntry 91).shift := by
  decide +kernel

theorem depthFiveADMHQEntry92_checked : (depthFiveADMHQEntry 92).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage92_eq : depthFiveADMHQCornerImage 92 = cornerAdjustmentImages (depthFiveADMHQEntry 92).shift := by
  decide +kernel

theorem depthFiveADMHQEntry93_checked : (depthFiveADMHQEntry 93).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage93_eq : depthFiveADMHQCornerImage 93 = cornerAdjustmentImages (depthFiveADMHQEntry 93).shift := by
  decide +kernel

theorem depthFiveADMHQEntry94_checked : (depthFiveADMHQEntry 94).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage94_eq : depthFiveADMHQCornerImage 94 = cornerAdjustmentImages (depthFiveADMHQEntry 94).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
