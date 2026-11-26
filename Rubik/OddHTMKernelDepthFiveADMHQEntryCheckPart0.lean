module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry0_checked : (depthFiveADMHQEntry 0).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage0_eq : depthFiveADMHQCornerImage 0 = cornerAdjustmentImages (depthFiveADMHQEntry 0).shift := by
  decide +kernel

theorem depthFiveADMHQEntry1_checked : (depthFiveADMHQEntry 1).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage1_eq : depthFiveADMHQCornerImage 1 = cornerAdjustmentImages (depthFiveADMHQEntry 1).shift := by
  decide +kernel

theorem depthFiveADMHQEntry2_checked : (depthFiveADMHQEntry 2).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage2_eq : depthFiveADMHQCornerImage 2 = cornerAdjustmentImages (depthFiveADMHQEntry 2).shift := by
  decide +kernel

theorem depthFiveADMHQEntry3_checked : (depthFiveADMHQEntry 3).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage3_eq : depthFiveADMHQCornerImage 3 = cornerAdjustmentImages (depthFiveADMHQEntry 3).shift := by
  decide +kernel

theorem depthFiveADMHQEntry4_checked : (depthFiveADMHQEntry 4).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage4_eq : depthFiveADMHQCornerImage 4 = cornerAdjustmentImages (depthFiveADMHQEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
