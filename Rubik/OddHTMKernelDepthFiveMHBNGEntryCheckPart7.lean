module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry35_checked : (depthFiveMHBNGEntry 35).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage35_eq : depthFiveMHBNGCornerImage 35 = cornerAdjustmentImages (depthFiveMHBNGEntry 35).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry36_checked : (depthFiveMHBNGEntry 36).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage36_eq : depthFiveMHBNGCornerImage 36 = cornerAdjustmentImages (depthFiveMHBNGEntry 36).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry37_checked : (depthFiveMHBNGEntry 37).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage37_eq : depthFiveMHBNGCornerImage 37 = cornerAdjustmentImages (depthFiveMHBNGEntry 37).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry38_checked : (depthFiveMHBNGEntry 38).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage38_eq : depthFiveMHBNGCornerImage 38 = cornerAdjustmentImages (depthFiveMHBNGEntry 38).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry39_checked : (depthFiveMHBNGEntry 39).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage39_eq : depthFiveMHBNGCornerImage 39 = cornerAdjustmentImages (depthFiveMHBNGEntry 39).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
