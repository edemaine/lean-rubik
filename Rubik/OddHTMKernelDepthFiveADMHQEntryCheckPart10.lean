module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry50_checked : (depthFiveADMHQEntry 50).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage50_eq : depthFiveADMHQCornerImage 50 = cornerAdjustmentImages (depthFiveADMHQEntry 50).shift := by
  decide +kernel

theorem depthFiveADMHQEntry51_checked : (depthFiveADMHQEntry 51).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage51_eq : depthFiveADMHQCornerImage 51 = cornerAdjustmentImages (depthFiveADMHQEntry 51).shift := by
  decide +kernel

theorem depthFiveADMHQEntry52_checked : (depthFiveADMHQEntry 52).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage52_eq : depthFiveADMHQCornerImage 52 = cornerAdjustmentImages (depthFiveADMHQEntry 52).shift := by
  decide +kernel

theorem depthFiveADMHQEntry53_checked : (depthFiveADMHQEntry 53).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage53_eq : depthFiveADMHQCornerImage 53 = cornerAdjustmentImages (depthFiveADMHQEntry 53).shift := by
  decide +kernel

theorem depthFiveADMHQEntry54_checked : (depthFiveADMHQEntry 54).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage54_eq : depthFiveADMHQCornerImage 54 = cornerAdjustmentImages (depthFiveADMHQEntry 54).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
