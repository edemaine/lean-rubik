module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry10_checked : (depthFiveADMHPEntry 10).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage10_eq : depthFiveADMHPCornerImage 10 = cornerAdjustmentImages (depthFiveADMHPEntry 10).shift := by
  decide +kernel

theorem depthFiveADMHPEntry11_checked : (depthFiveADMHPEntry 11).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage11_eq : depthFiveADMHPCornerImage 11 = cornerAdjustmentImages (depthFiveADMHPEntry 11).shift := by
  decide +kernel

theorem depthFiveADMHPEntry12_checked : (depthFiveADMHPEntry 12).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage12_eq : depthFiveADMHPCornerImage 12 = cornerAdjustmentImages (depthFiveADMHPEntry 12).shift := by
  decide +kernel

theorem depthFiveADMHPEntry13_checked : (depthFiveADMHPEntry 13).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage13_eq : depthFiveADMHPCornerImage 13 = cornerAdjustmentImages (depthFiveADMHPEntry 13).shift := by
  decide +kernel

theorem depthFiveADMHPEntry14_checked : (depthFiveADMHPEntry 14).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage14_eq : depthFiveADMHPCornerImage 14 = cornerAdjustmentImages (depthFiveADMHPEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
