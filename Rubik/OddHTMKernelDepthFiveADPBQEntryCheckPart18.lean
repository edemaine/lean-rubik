module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry90_checked : (depthFiveADPBQEntry 90).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage90_eq : depthFiveADPBQCornerImage 90 = cornerAdjustmentImages (depthFiveADPBQEntry 90).shift := by
  decide +kernel

theorem depthFiveADPBQEntry91_checked : (depthFiveADPBQEntry 91).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage91_eq : depthFiveADPBQCornerImage 91 = cornerAdjustmentImages (depthFiveADPBQEntry 91).shift := by
  decide +kernel

theorem depthFiveADPBQEntry92_checked : (depthFiveADPBQEntry 92).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage92_eq : depthFiveADPBQCornerImage 92 = cornerAdjustmentImages (depthFiveADPBQEntry 92).shift := by
  decide +kernel

theorem depthFiveADPBQEntry93_checked : (depthFiveADPBQEntry 93).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage93_eq : depthFiveADPBQCornerImage 93 = cornerAdjustmentImages (depthFiveADPBQEntry 93).shift := by
  decide +kernel

theorem depthFiveADPBQEntry94_checked : (depthFiveADPBQEntry 94).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage94_eq : depthFiveADPBQCornerImage 94 = cornerAdjustmentImages (depthFiveADPBQEntry 94).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
