module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry25_checked : (depthFiveMBKBMEntry 25).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage25_eq : depthFiveMBKBMCornerImage 25 = cornerAdjustmentImages (depthFiveMBKBMEntry 25).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry26_checked : (depthFiveMBKBMEntry 26).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage26_eq : depthFiveMBKBMCornerImage 26 = cornerAdjustmentImages (depthFiveMBKBMEntry 26).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry27_checked : (depthFiveMBKBMEntry 27).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage27_eq : depthFiveMBKBMCornerImage 27 = cornerAdjustmentImages (depthFiveMBKBMEntry 27).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry28_checked : (depthFiveMBKBMEntry 28).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage28_eq : depthFiveMBKBMCornerImage 28 = cornerAdjustmentImages (depthFiveMBKBMEntry 28).shift := by
  decide +kernel

theorem depthFiveMBKBMEntry29_checked : (depthFiveMBKBMEntry 29).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage29_eq : depthFiveMBKBMCornerImage 29 = cornerAdjustmentImages (depthFiveMBKBMEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
