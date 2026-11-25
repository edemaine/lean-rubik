module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry0_checked : (depthFiveADMBKEntry 0).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage0_eq : depthFiveADMBKCornerImage 0 = cornerAdjustmentImages (depthFiveADMBKEntry 0).shift := by
  decide +kernel

theorem depthFiveADMBKEntry1_checked : (depthFiveADMBKEntry 1).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage1_eq : depthFiveADMBKCornerImage 1 = cornerAdjustmentImages (depthFiveADMBKEntry 1).shift := by
  decide +kernel

theorem depthFiveADMBKEntry2_checked : (depthFiveADMBKEntry 2).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage2_eq : depthFiveADMBKCornerImage 2 = cornerAdjustmentImages (depthFiveADMBKEntry 2).shift := by
  decide +kernel

theorem depthFiveADMBKEntry3_checked : (depthFiveADMBKEntry 3).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage3_eq : depthFiveADMBKCornerImage 3 = cornerAdjustmentImages (depthFiveADMBKEntry 3).shift := by
  decide +kernel

theorem depthFiveADMBKEntry4_checked : (depthFiveADMBKEntry 4).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage4_eq : depthFiveADMBKCornerImage 4 = cornerAdjustmentImages (depthFiveADMBKEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
