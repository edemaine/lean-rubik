module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry10_checked : (depthFiveMHBNGEntry 10).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage10_eq : depthFiveMHBNGCornerImage 10 = cornerAdjustmentImages (depthFiveMHBNGEntry 10).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry11_checked : (depthFiveMHBNGEntry 11).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage11_eq : depthFiveMHBNGCornerImage 11 = cornerAdjustmentImages (depthFiveMHBNGEntry 11).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry12_checked : (depthFiveMHBNGEntry 12).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage12_eq : depthFiveMHBNGCornerImage 12 = cornerAdjustmentImages (depthFiveMHBNGEntry 12).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry13_checked : (depthFiveMHBNGEntry 13).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage13_eq : depthFiveMHBNGCornerImage 13 = cornerAdjustmentImages (depthFiveMHBNGEntry 13).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry14_checked : (depthFiveMHBNGEntry 14).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage14_eq : depthFiveMHBNGCornerImage 14 = cornerAdjustmentImages (depthFiveMHBNGEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
