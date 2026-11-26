module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry10_checked : (depthFiveADMHKEntry 10).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage10_eq : depthFiveADMHKCornerImage 10 = cornerAdjustmentImages (depthFiveADMHKEntry 10).shift := by
  decide +kernel

theorem depthFiveADMHKEntry11_checked : (depthFiveADMHKEntry 11).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage11_eq : depthFiveADMHKCornerImage 11 = cornerAdjustmentImages (depthFiveADMHKEntry 11).shift := by
  decide +kernel

theorem depthFiveADMHKEntry12_checked : (depthFiveADMHKEntry 12).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage12_eq : depthFiveADMHKCornerImage 12 = cornerAdjustmentImages (depthFiveADMHKEntry 12).shift := by
  decide +kernel

theorem depthFiveADMHKEntry13_checked : (depthFiveADMHKEntry 13).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage13_eq : depthFiveADMHKCornerImage 13 = cornerAdjustmentImages (depthFiveADMHKEntry 13).shift := by
  decide +kernel

theorem depthFiveADMHKEntry14_checked : (depthFiveADMHKEntry 14).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage14_eq : depthFiveADMHKCornerImage 14 = cornerAdjustmentImages (depthFiveADMHKEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
