module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry5_checked : (depthFiveADMBKEntry 5).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage5_eq : depthFiveADMBKCornerImage 5 = cornerAdjustmentImages (depthFiveADMBKEntry 5).shift := by
  decide +kernel

theorem depthFiveADMBKEntry6_checked : (depthFiveADMBKEntry 6).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage6_eq : depthFiveADMBKCornerImage 6 = cornerAdjustmentImages (depthFiveADMBKEntry 6).shift := by
  decide +kernel

theorem depthFiveADMBKEntry7_checked : (depthFiveADMBKEntry 7).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage7_eq : depthFiveADMBKCornerImage 7 = cornerAdjustmentImages (depthFiveADMBKEntry 7).shift := by
  decide +kernel

theorem depthFiveADMBKEntry8_checked : (depthFiveADMBKEntry 8).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage8_eq : depthFiveADMBKCornerImage 8 = cornerAdjustmentImages (depthFiveADMBKEntry 8).shift := by
  decide +kernel

theorem depthFiveADMBKEntry9_checked : (depthFiveADMBKEntry 9).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage9_eq : depthFiveADMBKCornerImage 9 = cornerAdjustmentImages (depthFiveADMBKEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
