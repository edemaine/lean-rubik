module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry5_checked : (depthFiveMBKBMEntry 5).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage5_eq : depthFiveMBKBMCornerImage 5 = cornerAdjustmentImages (depthFiveMBKBMEntry 5).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry6_checked : (depthFiveMBKBMEntry 6).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage6_eq : depthFiveMBKBMCornerImage 6 = cornerAdjustmentImages (depthFiveMBKBMEntry 6).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry7_checked : (depthFiveMBKBMEntry 7).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage7_eq : depthFiveMBKBMCornerImage 7 = cornerAdjustmentImages (depthFiveMBKBMEntry 7).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry8_checked : (depthFiveMBKBMEntry 8).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage8_eq : depthFiveMBKBMCornerImage 8 = cornerAdjustmentImages (depthFiveMBKBMEntry 8).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry9_checked : (depthFiveMBKBMEntry 9).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage9_eq : depthFiveMBKBMCornerImage 9 = cornerAdjustmentImages (depthFiveMBKBMEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
