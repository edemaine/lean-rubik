module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry0_checked : (depthFiveADMHKEntry 0).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage0_eq : depthFiveADMHKCornerImage 0 = cornerAdjustmentImages (depthFiveADMHKEntry 0).shift := by
  decide +kernel

theorem depthFiveADMHKEntry1_checked : (depthFiveADMHKEntry 1).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage1_eq : depthFiveADMHKCornerImage 1 = cornerAdjustmentImages (depthFiveADMHKEntry 1).shift := by
  decide +kernel

theorem depthFiveADMHKEntry2_checked : (depthFiveADMHKEntry 2).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage2_eq : depthFiveADMHKCornerImage 2 = cornerAdjustmentImages (depthFiveADMHKEntry 2).shift := by
  decide +kernel

theorem depthFiveADMHKEntry3_checked : (depthFiveADMHKEntry 3).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage3_eq : depthFiveADMHKCornerImage 3 = cornerAdjustmentImages (depthFiveADMHKEntry 3).shift := by
  decide +kernel

theorem depthFiveADMHKEntry4_checked : (depthFiveADMHKEntry 4).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage4_eq : depthFiveADMHKCornerImage 4 = cornerAdjustmentImages (depthFiveADMHKEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
