module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry30_checked : (depthFiveADMHQEntry 30).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage30_eq : depthFiveADMHQCornerImage 30 = cornerAdjustmentImages (depthFiveADMHQEntry 30).shift := by
  decide +kernel

theorem depthFiveADMHQEntry31_checked : (depthFiveADMHQEntry 31).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage31_eq : depthFiveADMHQCornerImage 31 = cornerAdjustmentImages (depthFiveADMHQEntry 31).shift := by
  decide +kernel

theorem depthFiveADMHQEntry32_checked : (depthFiveADMHQEntry 32).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage32_eq : depthFiveADMHQCornerImage 32 = cornerAdjustmentImages (depthFiveADMHQEntry 32).shift := by
  decide +kernel

theorem depthFiveADMHQEntry33_checked : (depthFiveADMHQEntry 33).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage33_eq : depthFiveADMHQCornerImage 33 = cornerAdjustmentImages (depthFiveADMHQEntry 33).shift := by
  decide +kernel

theorem depthFiveADMHQEntry34_checked : (depthFiveADMHQEntry 34).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage34_eq : depthFiveADMHQCornerImage 34 = cornerAdjustmentImages (depthFiveADMHQEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
