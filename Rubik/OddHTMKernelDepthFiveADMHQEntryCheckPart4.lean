module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry20_checked : (depthFiveADMHQEntry 20).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage20_eq : depthFiveADMHQCornerImage 20 = cornerAdjustmentImages (depthFiveADMHQEntry 20).shift := by
  decide +kernel

theorem depthFiveADMHQEntry21_checked : (depthFiveADMHQEntry 21).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage21_eq : depthFiveADMHQCornerImage 21 = cornerAdjustmentImages (depthFiveADMHQEntry 21).shift := by
  decide +kernel

theorem depthFiveADMHQEntry22_checked : (depthFiveADMHQEntry 22).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage22_eq : depthFiveADMHQCornerImage 22 = cornerAdjustmentImages (depthFiveADMHQEntry 22).shift := by
  decide +kernel

theorem depthFiveADMHQEntry23_checked : (depthFiveADMHQEntry 23).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage23_eq : depthFiveADMHQCornerImage 23 = cornerAdjustmentImages (depthFiveADMHQEntry 23).shift := by
  decide +kernel

theorem depthFiveADMHQEntry24_checked : (depthFiveADMHQEntry 24).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage24_eq : depthFiveADMHQCornerImage 24 = cornerAdjustmentImages (depthFiveADMHQEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
