module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry60_checked : (depthFiveADPBQEntry 60).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage60_eq : depthFiveADPBQCornerImage 60 = cornerAdjustmentImages (depthFiveADPBQEntry 60).shift := by
  decide +kernel

theorem depthFiveADPBQEntry61_checked : (depthFiveADPBQEntry 61).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage61_eq : depthFiveADPBQCornerImage 61 = cornerAdjustmentImages (depthFiveADPBQEntry 61).shift := by
  decide +kernel

theorem depthFiveADPBQEntry62_checked : (depthFiveADPBQEntry 62).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage62_eq : depthFiveADPBQCornerImage 62 = cornerAdjustmentImages (depthFiveADPBQEntry 62).shift := by
  decide +kernel

theorem depthFiveADPBQEntry63_checked : (depthFiveADPBQEntry 63).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage63_eq : depthFiveADPBQCornerImage 63 = cornerAdjustmentImages (depthFiveADPBQEntry 63).shift := by
  decide +kernel

theorem depthFiveADPBQEntry64_checked : (depthFiveADPBQEntry 64).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage64_eq : depthFiveADPBQCornerImage 64 = cornerAdjustmentImages (depthFiveADPBQEntry 64).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
