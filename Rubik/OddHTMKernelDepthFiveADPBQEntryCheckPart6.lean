module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry30_checked : (depthFiveADPBQEntry 30).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage30_eq : depthFiveADPBQCornerImage 30 = cornerAdjustmentImages (depthFiveADPBQEntry 30).shift := by
  decide +kernel

theorem depthFiveADPBQEntry31_checked : (depthFiveADPBQEntry 31).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage31_eq : depthFiveADPBQCornerImage 31 = cornerAdjustmentImages (depthFiveADPBQEntry 31).shift := by
  decide +kernel

theorem depthFiveADPBQEntry32_checked : (depthFiveADPBQEntry 32).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage32_eq : depthFiveADPBQCornerImage 32 = cornerAdjustmentImages (depthFiveADPBQEntry 32).shift := by
  decide +kernel

theorem depthFiveADPBQEntry33_checked : (depthFiveADPBQEntry 33).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage33_eq : depthFiveADPBQCornerImage 33 = cornerAdjustmentImages (depthFiveADPBQEntry 33).shift := by
  decide +kernel

theorem depthFiveADPBQEntry34_checked : (depthFiveADPBQEntry 34).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage34_eq : depthFiveADPBQCornerImage 34 = cornerAdjustmentImages (depthFiveADPBQEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
