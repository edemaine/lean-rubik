module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry45_checked : (depthFiveADMHQEntry 45).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage45_eq : depthFiveADMHQCornerImage 45 = cornerAdjustmentImages (depthFiveADMHQEntry 45).shift := by
  decide +kernel

theorem depthFiveADMHQEntry46_checked : (depthFiveADMHQEntry 46).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage46_eq : depthFiveADMHQCornerImage 46 = cornerAdjustmentImages (depthFiveADMHQEntry 46).shift := by
  decide +kernel

theorem depthFiveADMHQEntry47_checked : (depthFiveADMHQEntry 47).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage47_eq : depthFiveADMHQCornerImage 47 = cornerAdjustmentImages (depthFiveADMHQEntry 47).shift := by
  decide +kernel

theorem depthFiveADMHQEntry48_checked : (depthFiveADMHQEntry 48).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage48_eq : depthFiveADMHQCornerImage 48 = cornerAdjustmentImages (depthFiveADMHQEntry 48).shift := by
  decide +kernel

theorem depthFiveADMHQEntry49_checked : (depthFiveADMHQEntry 49).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage49_eq : depthFiveADMHQCornerImage 49 = cornerAdjustmentImages (depthFiveADMHQEntry 49).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
