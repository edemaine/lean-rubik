module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry30_checked : (depthFiveADMHKEntry 30).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage30_eq : depthFiveADMHKCornerImage 30 = cornerAdjustmentImages (depthFiveADMHKEntry 30).shift := by
  decide +kernel

theorem depthFiveADMHKEntry31_checked : (depthFiveADMHKEntry 31).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage31_eq : depthFiveADMHKCornerImage 31 = cornerAdjustmentImages (depthFiveADMHKEntry 31).shift := by
  decide +kernel

theorem depthFiveADMHKEntry32_checked : (depthFiveADMHKEntry 32).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage32_eq : depthFiveADMHKCornerImage 32 = cornerAdjustmentImages (depthFiveADMHKEntry 32).shift := by
  decide +kernel

theorem depthFiveADMHKEntry33_checked : (depthFiveADMHKEntry 33).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage33_eq : depthFiveADMHKCornerImage 33 = cornerAdjustmentImages (depthFiveADMHKEntry 33).shift := by
  decide +kernel

theorem depthFiveADMHKEntry34_checked : (depthFiveADMHKEntry 34).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage34_eq : depthFiveADMHKCornerImage 34 = cornerAdjustmentImages (depthFiveADMHKEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
