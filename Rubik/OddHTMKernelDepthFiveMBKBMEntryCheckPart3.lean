module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry15_checked : (depthFiveMBKBMEntry 15).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage15_eq : depthFiveMBKBMCornerImage 15 = cornerAdjustmentImages (depthFiveMBKBMEntry 15).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry16_checked : (depthFiveMBKBMEntry 16).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage16_eq : depthFiveMBKBMCornerImage 16 = cornerAdjustmentImages (depthFiveMBKBMEntry 16).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry17_checked : (depthFiveMBKBMEntry 17).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage17_eq : depthFiveMBKBMCornerImage 17 = cornerAdjustmentImages (depthFiveMBKBMEntry 17).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry18_checked : (depthFiveMBKBMEntry 18).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage18_eq : depthFiveMBKBMCornerImage 18 = cornerAdjustmentImages (depthFiveMBKBMEntry 18).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry19_checked : (depthFiveMBKBMEntry 19).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage19_eq : depthFiveMBKBMCornerImage 19 = cornerAdjustmentImages (depthFiveMBKBMEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
