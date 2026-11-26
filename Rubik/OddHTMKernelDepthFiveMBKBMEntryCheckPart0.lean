module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry0_checked : (depthFiveMBKBMEntry 0).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage0_eq : depthFiveMBKBMCornerImage 0 = cornerAdjustmentImages (depthFiveMBKBMEntry 0).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry1_checked : (depthFiveMBKBMEntry 1).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage1_eq : depthFiveMBKBMCornerImage 1 = cornerAdjustmentImages (depthFiveMBKBMEntry 1).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry2_checked : (depthFiveMBKBMEntry 2).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage2_eq : depthFiveMBKBMCornerImage 2 = cornerAdjustmentImages (depthFiveMBKBMEntry 2).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry3_checked : (depthFiveMBKBMEntry 3).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage3_eq : depthFiveMBKBMCornerImage 3 = cornerAdjustmentImages (depthFiveMBKBMEntry 3).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry4_checked : (depthFiveMBKBMEntry 4).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage4_eq : depthFiveMBKBMCornerImage 4 = cornerAdjustmentImages (depthFiveMBKBMEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
