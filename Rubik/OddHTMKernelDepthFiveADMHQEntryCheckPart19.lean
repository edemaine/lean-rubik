module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry95_checked : (depthFiveADMHQEntry 95).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage95_eq : depthFiveADMHQCornerImage 95 = cornerAdjustmentImages (depthFiveADMHQEntry 95).shift := by
  decide +kernel

theorem depthFiveADMHQEntry96_checked : (depthFiveADMHQEntry 96).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage96_eq : depthFiveADMHQCornerImage 96 = cornerAdjustmentImages (depthFiveADMHQEntry 96).shift := by
  decide +kernel

theorem depthFiveADMHQEntry97_checked : (depthFiveADMHQEntry 97).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage97_eq : depthFiveADMHQCornerImage 97 = cornerAdjustmentImages (depthFiveADMHQEntry 97).shift := by
  decide +kernel

theorem depthFiveADMHQEntry98_checked : (depthFiveADMHQEntry 98).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage98_eq : depthFiveADMHQCornerImage 98 = cornerAdjustmentImages (depthFiveADMHQEntry 98).shift := by
  decide +kernel

theorem depthFiveADMHQEntry99_checked : (depthFiveADMHQEntry 99).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage99_eq : depthFiveADMHQCornerImage 99 = cornerAdjustmentImages (depthFiveADMHQEntry 99).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
