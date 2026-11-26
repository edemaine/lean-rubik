module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry100_checked : (depthFiveADPBQEntry 100).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage100_eq : depthFiveADPBQCornerImage 100 = cornerAdjustmentImages (depthFiveADPBQEntry 100).shift := by
  decide +kernel

theorem depthFiveADPBQEntry101_checked : (depthFiveADPBQEntry 101).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage101_eq : depthFiveADPBQCornerImage 101 = cornerAdjustmentImages (depthFiveADPBQEntry 101).shift := by
  decide +kernel

theorem depthFiveADPBQEntry102_checked : (depthFiveADPBQEntry 102).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage102_eq : depthFiveADPBQCornerImage 102 = cornerAdjustmentImages (depthFiveADPBQEntry 102).shift := by
  decide +kernel

theorem depthFiveADPBQEntry103_checked : (depthFiveADPBQEntry 103).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage103_eq : depthFiveADPBQCornerImage 103 = cornerAdjustmentImages (depthFiveADPBQEntry 103).shift := by
  decide +kernel

theorem depthFiveADPBQEntry104_checked : (depthFiveADPBQEntry 104).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage104_eq : depthFiveADPBQCornerImage 104 = cornerAdjustmentImages (depthFiveADPBQEntry 104).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
