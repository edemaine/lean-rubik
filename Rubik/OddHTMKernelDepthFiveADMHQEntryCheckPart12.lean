module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry60_checked : (depthFiveADMHQEntry 60).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage60_eq : depthFiveADMHQCornerImage 60 = cornerAdjustmentImages (depthFiveADMHQEntry 60).shift := by
  decide +kernel

theorem depthFiveADMHQEntry61_checked : (depthFiveADMHQEntry 61).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage61_eq : depthFiveADMHQCornerImage 61 = cornerAdjustmentImages (depthFiveADMHQEntry 61).shift := by
  decide +kernel

theorem depthFiveADMHQEntry62_checked : (depthFiveADMHQEntry 62).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage62_eq : depthFiveADMHQCornerImage 62 = cornerAdjustmentImages (depthFiveADMHQEntry 62).shift := by
  decide +kernel

theorem depthFiveADMHQEntry63_checked : (depthFiveADMHQEntry 63).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage63_eq : depthFiveADMHQCornerImage 63 = cornerAdjustmentImages (depthFiveADMHQEntry 63).shift := by
  decide +kernel

theorem depthFiveADMHQEntry64_checked : (depthFiveADMHQEntry 64).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage64_eq : depthFiveADMHQCornerImage 64 = cornerAdjustmentImages (depthFiveADMHQEntry 64).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
