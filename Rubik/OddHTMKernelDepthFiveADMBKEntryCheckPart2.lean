module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry10_checked : (depthFiveADMBKEntry 10).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage10_eq : depthFiveADMBKCornerImage 10 = cornerAdjustmentImages (depthFiveADMBKEntry 10).shift := by
  decide +kernel

theorem depthFiveADMBKEntry11_checked : (depthFiveADMBKEntry 11).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage11_eq : depthFiveADMBKCornerImage 11 = cornerAdjustmentImages (depthFiveADMBKEntry 11).shift := by
  decide +kernel

theorem depthFiveADMBKEntry12_checked : (depthFiveADMBKEntry 12).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage12_eq : depthFiveADMBKCornerImage 12 = cornerAdjustmentImages (depthFiveADMBKEntry 12).shift := by
  decide +kernel

theorem depthFiveADMBKEntry13_checked : (depthFiveADMBKEntry 13).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage13_eq : depthFiveADMBKCornerImage 13 = cornerAdjustmentImages (depthFiveADMBKEntry 13).shift := by
  decide +kernel

theorem depthFiveADMBKEntry14_checked : (depthFiveADMBKEntry 14).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage14_eq : depthFiveADMBKCornerImage 14 = cornerAdjustmentImages (depthFiveADMBKEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
