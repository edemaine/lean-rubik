module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry20_checked : (depthFiveADMBKEntry 20).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage20_eq : depthFiveADMBKCornerImage 20 = cornerAdjustmentImages (depthFiveADMBKEntry 20).shift := by
  decide +kernel

theorem depthFiveADMBKEntry21_checked : (depthFiveADMBKEntry 21).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage21_eq : depthFiveADMBKCornerImage 21 = cornerAdjustmentImages (depthFiveADMBKEntry 21).shift := by
  decide +kernel

theorem depthFiveADMBKEntry22_checked : (depthFiveADMBKEntry 22).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage22_eq : depthFiveADMBKCornerImage 22 = cornerAdjustmentImages (depthFiveADMBKEntry 22).shift := by
  decide +kernel

theorem depthFiveADMBKEntry23_checked : (depthFiveADMBKEntry 23).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage23_eq : depthFiveADMBKCornerImage 23 = cornerAdjustmentImages (depthFiveADMBKEntry 23).shift := by
  decide +kernel

theorem depthFiveADMBKEntry24_checked : (depthFiveADMBKEntry 24).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage24_eq : depthFiveADMBKCornerImage 24 = cornerAdjustmentImages (depthFiveADMBKEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
