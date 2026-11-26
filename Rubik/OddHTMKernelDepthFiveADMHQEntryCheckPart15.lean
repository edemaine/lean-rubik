module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry75_checked : (depthFiveADMHQEntry 75).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage75_eq : depthFiveADMHQCornerImage 75 = cornerAdjustmentImages (depthFiveADMHQEntry 75).shift := by
  decide +kernel

theorem depthFiveADMHQEntry76_checked : (depthFiveADMHQEntry 76).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage76_eq : depthFiveADMHQCornerImage 76 = cornerAdjustmentImages (depthFiveADMHQEntry 76).shift := by
  decide +kernel

theorem depthFiveADMHQEntry77_checked : (depthFiveADMHQEntry 77).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage77_eq : depthFiveADMHQCornerImage 77 = cornerAdjustmentImages (depthFiveADMHQEntry 77).shift := by
  decide +kernel

theorem depthFiveADMHQEntry78_checked : (depthFiveADMHQEntry 78).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage78_eq : depthFiveADMHQCornerImage 78 = cornerAdjustmentImages (depthFiveADMHQEntry 78).shift := by
  decide +kernel

theorem depthFiveADMHQEntry79_checked : (depthFiveADMHQEntry 79).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage79_eq : depthFiveADMHQCornerImage 79 = cornerAdjustmentImages (depthFiveADMHQEntry 79).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
