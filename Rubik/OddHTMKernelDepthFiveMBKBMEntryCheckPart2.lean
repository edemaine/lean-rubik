module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry10_checked : (depthFiveMBKBMEntry 10).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage10_eq : depthFiveMBKBMCornerImage 10 = cornerAdjustmentImages (depthFiveMBKBMEntry 10).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry11_checked : (depthFiveMBKBMEntry 11).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage11_eq : depthFiveMBKBMCornerImage 11 = cornerAdjustmentImages (depthFiveMBKBMEntry 11).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry12_checked : (depthFiveMBKBMEntry 12).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage12_eq : depthFiveMBKBMCornerImage 12 = cornerAdjustmentImages (depthFiveMBKBMEntry 12).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry13_checked : (depthFiveMBKBMEntry 13).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage13_eq : depthFiveMBKBMCornerImage 13 = cornerAdjustmentImages (depthFiveMBKBMEntry 13).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry14_checked : (depthFiveMBKBMEntry 14).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage14_eq : depthFiveMBKBMCornerImage 14 = cornerAdjustmentImages (depthFiveMBKBMEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
