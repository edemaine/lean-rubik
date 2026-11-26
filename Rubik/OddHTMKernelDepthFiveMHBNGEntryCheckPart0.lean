module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry0_checked : (depthFiveMHBNGEntry 0).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage0_eq : depthFiveMHBNGCornerImage 0 = cornerAdjustmentImages (depthFiveMHBNGEntry 0).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry1_checked : (depthFiveMHBNGEntry 1).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage1_eq : depthFiveMHBNGCornerImage 1 = cornerAdjustmentImages (depthFiveMHBNGEntry 1).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry2_checked : (depthFiveMHBNGEntry 2).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage2_eq : depthFiveMHBNGCornerImage 2 = cornerAdjustmentImages (depthFiveMHBNGEntry 2).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry3_checked : (depthFiveMHBNGEntry 3).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage3_eq : depthFiveMHBNGCornerImage 3 = cornerAdjustmentImages (depthFiveMHBNGEntry 3).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry4_checked : (depthFiveMHBNGEntry 4).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage4_eq : depthFiveMHBNGCornerImage 4 = cornerAdjustmentImages (depthFiveMHBNGEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
