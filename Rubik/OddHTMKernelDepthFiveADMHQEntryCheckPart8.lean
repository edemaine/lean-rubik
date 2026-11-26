module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry40_checked : (depthFiveADMHQEntry 40).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage40_eq : depthFiveADMHQCornerImage 40 = cornerAdjustmentImages (depthFiveADMHQEntry 40).shift := by
  decide +kernel

theorem depthFiveADMHQEntry41_checked : (depthFiveADMHQEntry 41).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage41_eq : depthFiveADMHQCornerImage 41 = cornerAdjustmentImages (depthFiveADMHQEntry 41).shift := by
  decide +kernel

theorem depthFiveADMHQEntry42_checked : (depthFiveADMHQEntry 42).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage42_eq : depthFiveADMHQCornerImage 42 = cornerAdjustmentImages (depthFiveADMHQEntry 42).shift := by
  decide +kernel

theorem depthFiveADMHQEntry43_checked : (depthFiveADMHQEntry 43).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage43_eq : depthFiveADMHQCornerImage 43 = cornerAdjustmentImages (depthFiveADMHQEntry 43).shift := by
  decide +kernel

theorem depthFiveADMHQEntry44_checked : (depthFiveADMHQEntry 44).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage44_eq : depthFiveADMHQCornerImage 44 = cornerAdjustmentImages (depthFiveADMHQEntry 44).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
