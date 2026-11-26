module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry15_checked : (depthFiveADMHPEntry 15).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage15_eq : depthFiveADMHPCornerImage 15 = cornerAdjustmentImages (depthFiveADMHPEntry 15).shift := by
  decide +kernel

theorem depthFiveADMHPEntry16_checked : (depthFiveADMHPEntry 16).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage16_eq : depthFiveADMHPCornerImage 16 = cornerAdjustmentImages (depthFiveADMHPEntry 16).shift := by
  decide +kernel

theorem depthFiveADMHPEntry17_checked : (depthFiveADMHPEntry 17).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage17_eq : depthFiveADMHPCornerImage 17 = cornerAdjustmentImages (depthFiveADMHPEntry 17).shift := by
  decide +kernel

theorem depthFiveADMHPEntry18_checked : (depthFiveADMHPEntry 18).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage18_eq : depthFiveADMHPCornerImage 18 = cornerAdjustmentImages (depthFiveADMHPEntry 18).shift := by
  decide +kernel

theorem depthFiveADMHPEntry19_checked : (depthFiveADMHPEntry 19).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage19_eq : depthFiveADMHPCornerImage 19 = cornerAdjustmentImages (depthFiveADMHPEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
