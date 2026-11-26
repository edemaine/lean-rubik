module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry0_checked : (depthFiveADPBQEntry 0).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage0_eq : depthFiveADPBQCornerImage 0 = cornerAdjustmentImages (depthFiveADPBQEntry 0).shift := by
  decide +kernel

theorem depthFiveADPBQEntry1_checked : (depthFiveADPBQEntry 1).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage1_eq : depthFiveADPBQCornerImage 1 = cornerAdjustmentImages (depthFiveADPBQEntry 1).shift := by
  decide +kernel

theorem depthFiveADPBQEntry2_checked : (depthFiveADPBQEntry 2).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage2_eq : depthFiveADPBQCornerImage 2 = cornerAdjustmentImages (depthFiveADPBQEntry 2).shift := by
  decide +kernel

theorem depthFiveADPBQEntry3_checked : (depthFiveADPBQEntry 3).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage3_eq : depthFiveADPBQCornerImage 3 = cornerAdjustmentImages (depthFiveADPBQEntry 3).shift := by
  decide +kernel

theorem depthFiveADPBQEntry4_checked : (depthFiveADPBQEntry 4).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage4_eq : depthFiveADPBQCornerImage 4 = cornerAdjustmentImages (depthFiveADPBQEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
