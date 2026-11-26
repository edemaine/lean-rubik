module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry40_checked : (depthFiveADPBQEntry 40).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage40_eq : depthFiveADPBQCornerImage 40 = cornerAdjustmentImages (depthFiveADPBQEntry 40).shift := by
  decide +kernel

theorem depthFiveADPBQEntry41_checked : (depthFiveADPBQEntry 41).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage41_eq : depthFiveADPBQCornerImage 41 = cornerAdjustmentImages (depthFiveADPBQEntry 41).shift := by
  decide +kernel

theorem depthFiveADPBQEntry42_checked : (depthFiveADPBQEntry 42).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage42_eq : depthFiveADPBQCornerImage 42 = cornerAdjustmentImages (depthFiveADPBQEntry 42).shift := by
  decide +kernel

theorem depthFiveADPBQEntry43_checked : (depthFiveADPBQEntry 43).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage43_eq : depthFiveADPBQCornerImage 43 = cornerAdjustmentImages (depthFiveADPBQEntry 43).shift := by
  decide +kernel

theorem depthFiveADPBQEntry44_checked : (depthFiveADPBQEntry 44).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage44_eq : depthFiveADPBQCornerImage 44 = cornerAdjustmentImages (depthFiveADPBQEntry 44).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
