module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry5_checked : (depthFiveADMHPEntry 5).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage5_eq : depthFiveADMHPCornerImage 5 = cornerAdjustmentImages (depthFiveADMHPEntry 5).shift := by
  decide +kernel

theorem depthFiveADMHPEntry6_checked : (depthFiveADMHPEntry 6).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage6_eq : depthFiveADMHPCornerImage 6 = cornerAdjustmentImages (depthFiveADMHPEntry 6).shift := by
  decide +kernel

theorem depthFiveADMHPEntry7_checked : (depthFiveADMHPEntry 7).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage7_eq : depthFiveADMHPCornerImage 7 = cornerAdjustmentImages (depthFiveADMHPEntry 7).shift := by
  decide +kernel

theorem depthFiveADMHPEntry8_checked : (depthFiveADMHPEntry 8).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage8_eq : depthFiveADMHPCornerImage 8 = cornerAdjustmentImages (depthFiveADMHPEntry 8).shift := by
  decide +kernel

theorem depthFiveADMHPEntry9_checked : (depthFiveADMHPEntry 9).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage9_eq : depthFiveADMHPCornerImage 9 = cornerAdjustmentImages (depthFiveADMHPEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
