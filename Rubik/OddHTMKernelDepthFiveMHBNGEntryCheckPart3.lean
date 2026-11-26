module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry15_checked : (depthFiveMHBNGEntry 15).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage15_eq : depthFiveMHBNGCornerImage 15 = cornerAdjustmentImages (depthFiveMHBNGEntry 15).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry16_checked : (depthFiveMHBNGEntry 16).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage16_eq : depthFiveMHBNGCornerImage 16 = cornerAdjustmentImages (depthFiveMHBNGEntry 16).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry17_checked : (depthFiveMHBNGEntry 17).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage17_eq : depthFiveMHBNGCornerImage 17 = cornerAdjustmentImages (depthFiveMHBNGEntry 17).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry18_checked : (depthFiveMHBNGEntry 18).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage18_eq : depthFiveMHBNGCornerImage 18 = cornerAdjustmentImages (depthFiveMHBNGEntry 18).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry19_checked : (depthFiveMHBNGEntry 19).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage19_eq : depthFiveMHBNGCornerImage 19 = cornerAdjustmentImages (depthFiveMHBNGEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
