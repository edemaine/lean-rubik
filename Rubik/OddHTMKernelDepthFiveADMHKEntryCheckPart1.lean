module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry5_checked : (depthFiveADMHKEntry 5).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage5_eq : depthFiveADMHKCornerImage 5 = cornerAdjustmentImages (depthFiveADMHKEntry 5).shift := by
  decide +kernel

theorem depthFiveADMHKEntry6_checked : (depthFiveADMHKEntry 6).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage6_eq : depthFiveADMHKCornerImage 6 = cornerAdjustmentImages (depthFiveADMHKEntry 6).shift := by
  decide +kernel

theorem depthFiveADMHKEntry7_checked : (depthFiveADMHKEntry 7).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage7_eq : depthFiveADMHKCornerImage 7 = cornerAdjustmentImages (depthFiveADMHKEntry 7).shift := by
  decide +kernel

theorem depthFiveADMHKEntry8_checked : (depthFiveADMHKEntry 8).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage8_eq : depthFiveADMHKCornerImage 8 = cornerAdjustmentImages (depthFiveADMHKEntry 8).shift := by
  decide +kernel

theorem depthFiveADMHKEntry9_checked : (depthFiveADMHKEntry 9).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage9_eq : depthFiveADMHKCornerImage 9 = cornerAdjustmentImages (depthFiveADMHKEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
