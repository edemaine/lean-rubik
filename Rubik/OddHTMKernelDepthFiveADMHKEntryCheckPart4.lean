module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry20_checked : (depthFiveADMHKEntry 20).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage20_eq : depthFiveADMHKCornerImage 20 = cornerAdjustmentImages (depthFiveADMHKEntry 20).shift := by
  decide +kernel

theorem depthFiveADMHKEntry21_checked : (depthFiveADMHKEntry 21).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage21_eq : depthFiveADMHKCornerImage 21 = cornerAdjustmentImages (depthFiveADMHKEntry 21).shift := by
  decide +kernel

theorem depthFiveADMHKEntry22_checked : (depthFiveADMHKEntry 22).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage22_eq : depthFiveADMHKCornerImage 22 = cornerAdjustmentImages (depthFiveADMHKEntry 22).shift := by
  decide +kernel

theorem depthFiveADMHKEntry23_checked : (depthFiveADMHKEntry 23).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage23_eq : depthFiveADMHKCornerImage 23 = cornerAdjustmentImages (depthFiveADMHKEntry 23).shift := by
  decide +kernel

theorem depthFiveADMHKEntry24_checked : (depthFiveADMHKEntry 24).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage24_eq : depthFiveADMHKCornerImage 24 = cornerAdjustmentImages (depthFiveADMHKEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
