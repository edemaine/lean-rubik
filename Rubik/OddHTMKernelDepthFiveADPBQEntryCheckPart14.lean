module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry70_checked : (depthFiveADPBQEntry 70).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage70_eq : depthFiveADPBQCornerImage 70 = cornerAdjustmentImages (depthFiveADPBQEntry 70).shift := by
  decide +kernel

theorem depthFiveADPBQEntry71_checked : (depthFiveADPBQEntry 71).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage71_eq : depthFiveADPBQCornerImage 71 = cornerAdjustmentImages (depthFiveADPBQEntry 71).shift := by
  decide +kernel

theorem depthFiveADPBQEntry72_checked : (depthFiveADPBQEntry 72).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage72_eq : depthFiveADPBQCornerImage 72 = cornerAdjustmentImages (depthFiveADPBQEntry 72).shift := by
  decide +kernel

theorem depthFiveADPBQEntry73_checked : (depthFiveADPBQEntry 73).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage73_eq : depthFiveADPBQCornerImage 73 = cornerAdjustmentImages (depthFiveADPBQEntry 73).shift := by
  decide +kernel

theorem depthFiveADPBQEntry74_checked : (depthFiveADPBQEntry 74).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage74_eq : depthFiveADPBQCornerImage 74 = cornerAdjustmentImages (depthFiveADPBQEntry 74).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
