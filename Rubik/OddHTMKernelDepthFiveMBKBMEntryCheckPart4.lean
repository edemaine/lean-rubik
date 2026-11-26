module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry20_checked : (depthFiveMBKBMEntry 20).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage20_eq : depthFiveMBKBMCornerImage 20 = cornerAdjustmentImages (depthFiveMBKBMEntry 20).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry21_checked : (depthFiveMBKBMEntry 21).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage21_eq : depthFiveMBKBMCornerImage 21 = cornerAdjustmentImages (depthFiveMBKBMEntry 21).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry22_checked : (depthFiveMBKBMEntry 22).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage22_eq : depthFiveMBKBMCornerImage 22 = cornerAdjustmentImages (depthFiveMBKBMEntry 22).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry23_checked : (depthFiveMBKBMEntry 23).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage23_eq : depthFiveMBKBMCornerImage 23 = cornerAdjustmentImages (depthFiveMBKBMEntry 23).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry24_checked : (depthFiveMBKBMEntry 24).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage24_eq : depthFiveMBKBMCornerImage 24 = cornerAdjustmentImages (depthFiveMBKBMEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
