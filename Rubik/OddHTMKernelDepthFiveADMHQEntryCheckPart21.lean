module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry105_checked : (depthFiveADMHQEntry 105).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage105_eq : depthFiveADMHQCornerImage 105 = cornerAdjustmentImages (depthFiveADMHQEntry 105).shift := by
  decide +kernel

theorem depthFiveADMHQEntry106_checked : (depthFiveADMHQEntry 106).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage106_eq : depthFiveADMHQCornerImage 106 = cornerAdjustmentImages (depthFiveADMHQEntry 106).shift := by
  decide +kernel

theorem depthFiveADMHQEntry107_checked : (depthFiveADMHQEntry 107).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage107_eq : depthFiveADMHQCornerImage 107 = cornerAdjustmentImages (depthFiveADMHQEntry 107).shift := by
  decide +kernel

theorem depthFiveADMHQEntry108_checked : (depthFiveADMHQEntry 108).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage108_eq : depthFiveADMHQCornerImage 108 = cornerAdjustmentImages (depthFiveADMHQEntry 108).shift := by
  decide +kernel

theorem depthFiveADMHQEntry109_checked : (depthFiveADMHQEntry 109).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage109_eq : depthFiveADMHQCornerImage 109 = cornerAdjustmentImages (depthFiveADMHQEntry 109).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
