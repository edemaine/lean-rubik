module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry25_checked : (depthFiveMHBNGEntry 25).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage25_eq : depthFiveMHBNGCornerImage 25 = cornerAdjustmentImages (depthFiveMHBNGEntry 25).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry26_checked : (depthFiveMHBNGEntry 26).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage26_eq : depthFiveMHBNGCornerImage 26 = cornerAdjustmentImages (depthFiveMHBNGEntry 26).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry27_checked : (depthFiveMHBNGEntry 27).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage27_eq : depthFiveMHBNGCornerImage 27 = cornerAdjustmentImages (depthFiveMHBNGEntry 27).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry28_checked : (depthFiveMHBNGEntry 28).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage28_eq : depthFiveMHBNGCornerImage 28 = cornerAdjustmentImages (depthFiveMHBNGEntry 28).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry29_checked : (depthFiveMHBNGEntry 29).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage29_eq : depthFiveMHBNGCornerImage 29 = cornerAdjustmentImages (depthFiveMHBNGEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
