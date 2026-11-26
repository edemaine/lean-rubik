module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry70_checked : (depthFiveADMHQEntry 70).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage70_eq : depthFiveADMHQCornerImage 70 = cornerAdjustmentImages (depthFiveADMHQEntry 70).shift := by
  decide +kernel

theorem depthFiveADMHQEntry71_checked : (depthFiveADMHQEntry 71).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage71_eq : depthFiveADMHQCornerImage 71 = cornerAdjustmentImages (depthFiveADMHQEntry 71).shift := by
  decide +kernel

theorem depthFiveADMHQEntry72_checked : (depthFiveADMHQEntry 72).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage72_eq : depthFiveADMHQCornerImage 72 = cornerAdjustmentImages (depthFiveADMHQEntry 72).shift := by
  decide +kernel

theorem depthFiveADMHQEntry73_checked : (depthFiveADMHQEntry 73).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage73_eq : depthFiveADMHQCornerImage 73 = cornerAdjustmentImages (depthFiveADMHQEntry 73).shift := by
  decide +kernel

theorem depthFiveADMHQEntry74_checked : (depthFiveADMHQEntry 74).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage74_eq : depthFiveADMHQCornerImage 74 = cornerAdjustmentImages (depthFiveADMHQEntry 74).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
