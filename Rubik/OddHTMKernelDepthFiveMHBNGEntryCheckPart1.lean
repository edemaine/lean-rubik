module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry5_checked : (depthFiveMHBNGEntry 5).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage5_eq : depthFiveMHBNGCornerImage 5 = cornerAdjustmentImages (depthFiveMHBNGEntry 5).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry6_checked : (depthFiveMHBNGEntry 6).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage6_eq : depthFiveMHBNGCornerImage 6 = cornerAdjustmentImages (depthFiveMHBNGEntry 6).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry7_checked : (depthFiveMHBNGEntry 7).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage7_eq : depthFiveMHBNGCornerImage 7 = cornerAdjustmentImages (depthFiveMHBNGEntry 7).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry8_checked : (depthFiveMHBNGEntry 8).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage8_eq : depthFiveMHBNGCornerImage 8 = cornerAdjustmentImages (depthFiveMHBNGEntry 8).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry9_checked : (depthFiveMHBNGEntry 9).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage9_eq : depthFiveMHBNGCornerImage 9 = cornerAdjustmentImages (depthFiveMHBNGEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
