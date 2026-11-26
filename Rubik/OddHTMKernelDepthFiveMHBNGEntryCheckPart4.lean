module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry20_checked : (depthFiveMHBNGEntry 20).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage20_eq : depthFiveMHBNGCornerImage 20 = cornerAdjustmentImages (depthFiveMHBNGEntry 20).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry21_checked : (depthFiveMHBNGEntry 21).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage21_eq : depthFiveMHBNGCornerImage 21 = cornerAdjustmentImages (depthFiveMHBNGEntry 21).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry22_checked : (depthFiveMHBNGEntry 22).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage22_eq : depthFiveMHBNGCornerImage 22 = cornerAdjustmentImages (depthFiveMHBNGEntry 22).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry23_checked : (depthFiveMHBNGEntry 23).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage23_eq : depthFiveMHBNGCornerImage 23 = cornerAdjustmentImages (depthFiveMHBNGEntry 23).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry24_checked : (depthFiveMHBNGEntry 24).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage24_eq : depthFiveMHBNGCornerImage 24 = cornerAdjustmentImages (depthFiveMHBNGEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
