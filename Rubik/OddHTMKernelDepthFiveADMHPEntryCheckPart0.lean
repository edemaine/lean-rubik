module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry0_checked : (depthFiveADMHPEntry 0).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage0_eq : depthFiveADMHPCornerImage 0 = cornerAdjustmentImages (depthFiveADMHPEntry 0).shift := by
  decide +kernel

theorem depthFiveADMHPEntry1_checked : (depthFiveADMHPEntry 1).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage1_eq : depthFiveADMHPCornerImage 1 = cornerAdjustmentImages (depthFiveADMHPEntry 1).shift := by
  decide +kernel

theorem depthFiveADMHPEntry2_checked : (depthFiveADMHPEntry 2).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage2_eq : depthFiveADMHPCornerImage 2 = cornerAdjustmentImages (depthFiveADMHPEntry 2).shift := by
  decide +kernel

theorem depthFiveADMHPEntry3_checked : (depthFiveADMHPEntry 3).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage3_eq : depthFiveADMHPCornerImage 3 = cornerAdjustmentImages (depthFiveADMHPEntry 3).shift := by
  decide +kernel

theorem depthFiveADMHPEntry4_checked : (depthFiveADMHPEntry 4).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage4_eq : depthFiveADMHPCornerImage 4 = cornerAdjustmentImages (depthFiveADMHPEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
