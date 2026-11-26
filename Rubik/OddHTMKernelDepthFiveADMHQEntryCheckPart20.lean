module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry100_checked : (depthFiveADMHQEntry 100).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage100_eq : depthFiveADMHQCornerImage 100 = cornerAdjustmentImages (depthFiveADMHQEntry 100).shift := by
  decide +kernel

theorem depthFiveADMHQEntry101_checked : (depthFiveADMHQEntry 101).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage101_eq : depthFiveADMHQCornerImage 101 = cornerAdjustmentImages (depthFiveADMHQEntry 101).shift := by
  decide +kernel

theorem depthFiveADMHQEntry102_checked : (depthFiveADMHQEntry 102).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage102_eq : depthFiveADMHQCornerImage 102 = cornerAdjustmentImages (depthFiveADMHQEntry 102).shift := by
  decide +kernel

theorem depthFiveADMHQEntry103_checked : (depthFiveADMHQEntry 103).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage103_eq : depthFiveADMHQCornerImage 103 = cornerAdjustmentImages (depthFiveADMHQEntry 103).shift := by
  decide +kernel

theorem depthFiveADMHQEntry104_checked : (depthFiveADMHQEntry 104).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage104_eq : depthFiveADMHQCornerImage 104 = cornerAdjustmentImages (depthFiveADMHQEntry 104).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
