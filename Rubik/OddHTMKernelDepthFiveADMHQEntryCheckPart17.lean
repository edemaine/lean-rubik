module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry85_checked : (depthFiveADMHQEntry 85).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage85_eq : depthFiveADMHQCornerImage 85 = cornerAdjustmentImages (depthFiveADMHQEntry 85).shift := by
  decide +kernel

theorem depthFiveADMHQEntry86_checked : (depthFiveADMHQEntry 86).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage86_eq : depthFiveADMHQCornerImage 86 = cornerAdjustmentImages (depthFiveADMHQEntry 86).shift := by
  decide +kernel

theorem depthFiveADMHQEntry87_checked : (depthFiveADMHQEntry 87).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage87_eq : depthFiveADMHQCornerImage 87 = cornerAdjustmentImages (depthFiveADMHQEntry 87).shift := by
  decide +kernel

theorem depthFiveADMHQEntry88_checked : (depthFiveADMHQEntry 88).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage88_eq : depthFiveADMHQCornerImage 88 = cornerAdjustmentImages (depthFiveADMHQEntry 88).shift := by
  decide +kernel

theorem depthFiveADMHQEntry89_checked : (depthFiveADMHQEntry 89).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage89_eq : depthFiveADMHQCornerImage 89 = cornerAdjustmentImages (depthFiveADMHQEntry 89).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
