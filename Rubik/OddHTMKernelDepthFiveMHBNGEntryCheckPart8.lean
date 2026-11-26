module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry40_checked : (depthFiveMHBNGEntry 40).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage40_eq : depthFiveMHBNGCornerImage 40 = cornerAdjustmentImages (depthFiveMHBNGEntry 40).shift := by
  decide +kernel

theorem depthFiveMHBNGEntry41_checked : (depthFiveMHBNGEntry 41).check depthFiveMHBNGBase = true := by
  decide +kernel

theorem depthFiveMHBNGCornerImage41_eq : depthFiveMHBNGCornerImage 41 = cornerAdjustmentImages (depthFiveMHBNGEntry 41).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
