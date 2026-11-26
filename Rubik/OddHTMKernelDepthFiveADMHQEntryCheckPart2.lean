module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry10_checked : (depthFiveADMHQEntry 10).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage10_eq : depthFiveADMHQCornerImage 10 = cornerAdjustmentImages (depthFiveADMHQEntry 10).shift := by
  decide +kernel

theorem depthFiveADMHQEntry11_checked : (depthFiveADMHQEntry 11).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage11_eq : depthFiveADMHQCornerImage 11 = cornerAdjustmentImages (depthFiveADMHQEntry 11).shift := by
  decide +kernel

theorem depthFiveADMHQEntry12_checked : (depthFiveADMHQEntry 12).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage12_eq : depthFiveADMHQCornerImage 12 = cornerAdjustmentImages (depthFiveADMHQEntry 12).shift := by
  decide +kernel

theorem depthFiveADMHQEntry13_checked : (depthFiveADMHQEntry 13).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage13_eq : depthFiveADMHQCornerImage 13 = cornerAdjustmentImages (depthFiveADMHQEntry 13).shift := by
  decide +kernel

theorem depthFiveADMHQEntry14_checked : (depthFiveADMHQEntry 14).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage14_eq : depthFiveADMHQCornerImage 14 = cornerAdjustmentImages (depthFiveADMHQEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
