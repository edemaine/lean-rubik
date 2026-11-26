module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry5_checked : (depthFiveADPBQEntry 5).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage5_eq : depthFiveADPBQCornerImage 5 = cornerAdjustmentImages (depthFiveADPBQEntry 5).shift := by
  decide +kernel

theorem depthFiveADPBQEntry6_checked : (depthFiveADPBQEntry 6).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage6_eq : depthFiveADPBQCornerImage 6 = cornerAdjustmentImages (depthFiveADPBQEntry 6).shift := by
  decide +kernel

theorem depthFiveADPBQEntry7_checked : (depthFiveADPBQEntry 7).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage7_eq : depthFiveADPBQCornerImage 7 = cornerAdjustmentImages (depthFiveADPBQEntry 7).shift := by
  decide +kernel

theorem depthFiveADPBQEntry8_checked : (depthFiveADPBQEntry 8).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage8_eq : depthFiveADPBQCornerImage 8 = cornerAdjustmentImages (depthFiveADPBQEntry 8).shift := by
  decide +kernel

theorem depthFiveADPBQEntry9_checked : (depthFiveADPBQEntry 9).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage9_eq : depthFiveADPBQCornerImage 9 = cornerAdjustmentImages (depthFiveADPBQEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
