module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry30_checked : (depthFiveMHBNGEntry 30).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage30_eq : depthFiveMHBNGCornerImage 30 = cornerAdjustmentImages (depthFiveMHBNGEntry 30).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry31_checked : (depthFiveMHBNGEntry 31).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage31_eq : depthFiveMHBNGCornerImage 31 = cornerAdjustmentImages (depthFiveMHBNGEntry 31).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry32_checked : (depthFiveMHBNGEntry 32).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage32_eq : depthFiveMHBNGCornerImage 32 = cornerAdjustmentImages (depthFiveMHBNGEntry 32).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry33_checked : (depthFiveMHBNGEntry 33).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage33_eq : depthFiveMHBNGCornerImage 33 = cornerAdjustmentImages (depthFiveMHBNGEntry 33).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry34_checked : (depthFiveMHBNGEntry 34).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage34_eq : depthFiveMHBNGCornerImage 34 = cornerAdjustmentImages (depthFiveMHBNGEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
