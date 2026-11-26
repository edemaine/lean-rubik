module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry35_checked : (depthFiveADMHQEntry 35).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage35_eq : depthFiveADMHQCornerImage 35 = cornerAdjustmentImages (depthFiveADMHQEntry 35).shift := by
  decide +kernel

theorem depthFiveADMHQEntry36_checked : (depthFiveADMHQEntry 36).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage36_eq : depthFiveADMHQCornerImage 36 = cornerAdjustmentImages (depthFiveADMHQEntry 36).shift := by
  decide +kernel

theorem depthFiveADMHQEntry37_checked : (depthFiveADMHQEntry 37).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage37_eq : depthFiveADMHQCornerImage 37 = cornerAdjustmentImages (depthFiveADMHQEntry 37).shift := by
  decide +kernel

theorem depthFiveADMHQEntry38_checked : (depthFiveADMHQEntry 38).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage38_eq : depthFiveADMHQCornerImage 38 = cornerAdjustmentImages (depthFiveADMHQEntry 38).shift := by
  decide +kernel

theorem depthFiveADMHQEntry39_checked : (depthFiveADMHQEntry 39).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage39_eq : depthFiveADMHQCornerImage 39 = cornerAdjustmentImages (depthFiveADMHQEntry 39).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
