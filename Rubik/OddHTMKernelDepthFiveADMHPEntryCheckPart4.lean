module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry20_checked : (depthFiveADMHPEntry 20).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage20_eq : depthFiveADMHPCornerImage 20 = cornerAdjustmentImages (depthFiveADMHPEntry 20).shift := by
  decide +kernel

theorem depthFiveADMHPEntry21_checked : (depthFiveADMHPEntry 21).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage21_eq : depthFiveADMHPCornerImage 21 = cornerAdjustmentImages (depthFiveADMHPEntry 21).shift := by
  decide +kernel

theorem depthFiveADMHPEntry22_checked : (depthFiveADMHPEntry 22).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage22_eq : depthFiveADMHPCornerImage 22 = cornerAdjustmentImages (depthFiveADMHPEntry 22).shift := by
  decide +kernel

theorem depthFiveADMHPEntry23_checked : (depthFiveADMHPEntry 23).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage23_eq : depthFiveADMHPCornerImage 23 = cornerAdjustmentImages (depthFiveADMHPEntry 23).shift := by
  decide +kernel

theorem depthFiveADMHPEntry24_checked : (depthFiveADMHPEntry 24).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage24_eq : depthFiveADMHPCornerImage 24 = cornerAdjustmentImages (depthFiveADMHPEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
