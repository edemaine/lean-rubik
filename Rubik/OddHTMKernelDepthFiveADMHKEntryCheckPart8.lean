module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry40_checked : (depthFiveADMHKEntry 40).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage40_eq : depthFiveADMHKCornerImage 40 = cornerAdjustmentImages (depthFiveADMHKEntry 40).shift := by
  decide +kernel

theorem depthFiveADMHKEntry41_checked : (depthFiveADMHKEntry 41).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage41_eq : depthFiveADMHKCornerImage 41 = cornerAdjustmentImages (depthFiveADMHKEntry 41).shift := by
  decide +kernel

theorem depthFiveADMHKEntry42_checked : (depthFiveADMHKEntry 42).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage42_eq : depthFiveADMHKCornerImage 42 = cornerAdjustmentImages (depthFiveADMHKEntry 42).shift := by
  decide +kernel

theorem depthFiveADMHKEntry43_checked : (depthFiveADMHKEntry 43).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage43_eq : depthFiveADMHKCornerImage 43 = cornerAdjustmentImages (depthFiveADMHKEntry 43).shift := by
  decide +kernel

theorem depthFiveADMHKEntry44_checked : (depthFiveADMHKEntry 44).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage44_eq : depthFiveADMHKCornerImage 44 = cornerAdjustmentImages (depthFiveADMHKEntry 44).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
