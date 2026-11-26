module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry5_checked : (depthFiveADMHQEntry 5).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage5_eq : depthFiveADMHQCornerImage 5 = cornerAdjustmentImages (depthFiveADMHQEntry 5).shift := by
  decide +kernel

theorem depthFiveADMHQEntry6_checked : (depthFiveADMHQEntry 6).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage6_eq : depthFiveADMHQCornerImage 6 = cornerAdjustmentImages (depthFiveADMHQEntry 6).shift := by
  decide +kernel

theorem depthFiveADMHQEntry7_checked : (depthFiveADMHQEntry 7).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage7_eq : depthFiveADMHQCornerImage 7 = cornerAdjustmentImages (depthFiveADMHQEntry 7).shift := by
  decide +kernel

theorem depthFiveADMHQEntry8_checked : (depthFiveADMHQEntry 8).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage8_eq : depthFiveADMHQCornerImage 8 = cornerAdjustmentImages (depthFiveADMHQEntry 8).shift := by
  decide +kernel

theorem depthFiveADMHQEntry9_checked : (depthFiveADMHQEntry 9).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage9_eq : depthFiveADMHQCornerImage 9 = cornerAdjustmentImages (depthFiveADMHQEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
