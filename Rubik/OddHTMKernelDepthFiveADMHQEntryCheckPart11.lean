module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry55_checked : (depthFiveADMHQEntry 55).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage55_eq : depthFiveADMHQCornerImage 55 = cornerAdjustmentImages (depthFiveADMHQEntry 55).shift := by
  decide +kernel

theorem depthFiveADMHQEntry56_checked : (depthFiveADMHQEntry 56).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage56_eq : depthFiveADMHQCornerImage 56 = cornerAdjustmentImages (depthFiveADMHQEntry 56).shift := by
  decide +kernel

theorem depthFiveADMHQEntry57_checked : (depthFiveADMHQEntry 57).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage57_eq : depthFiveADMHQCornerImage 57 = cornerAdjustmentImages (depthFiveADMHQEntry 57).shift := by
  decide +kernel

theorem depthFiveADMHQEntry58_checked : (depthFiveADMHQEntry 58).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage58_eq : depthFiveADMHQCornerImage 58 = cornerAdjustmentImages (depthFiveADMHQEntry 58).shift := by
  decide +kernel

theorem depthFiveADMHQEntry59_checked : (depthFiveADMHQEntry 59).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage59_eq : depthFiveADMHQCornerImage 59 = cornerAdjustmentImages (depthFiveADMHQEntry 59).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
