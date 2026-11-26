module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry30_checked : (depthFiveMBKBMEntry 30).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage30_eq : depthFiveMBKBMCornerImage 30 = cornerAdjustmentImages (depthFiveMBKBMEntry 30).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry31_checked : (depthFiveMBKBMEntry 31).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage31_eq : depthFiveMBKBMCornerImage 31 = cornerAdjustmentImages (depthFiveMBKBMEntry 31).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry32_checked : (depthFiveMBKBMEntry 32).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage32_eq : depthFiveMBKBMCornerImage 32 = cornerAdjustmentImages (depthFiveMBKBMEntry 32).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry33_checked : (depthFiveMBKBMEntry 33).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage33_eq : depthFiveMBKBMCornerImage 33 = cornerAdjustmentImages (depthFiveMBKBMEntry 33).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry34_checked : (depthFiveMBKBMEntry 34).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage34_eq : depthFiveMBKBMCornerImage 34 = cornerAdjustmentImages (depthFiveMBKBMEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
