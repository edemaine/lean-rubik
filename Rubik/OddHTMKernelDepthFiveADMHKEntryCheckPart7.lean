module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry35_checked : (depthFiveADMHKEntry 35).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage35_eq : depthFiveADMHKCornerImage 35 = cornerAdjustmentImages (depthFiveADMHKEntry 35).shift := by
  decide +kernel

theorem depthFiveADMHKEntry36_checked : (depthFiveADMHKEntry 36).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage36_eq : depthFiveADMHKCornerImage 36 = cornerAdjustmentImages (depthFiveADMHKEntry 36).shift := by
  decide +kernel

theorem depthFiveADMHKEntry37_checked : (depthFiveADMHKEntry 37).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage37_eq : depthFiveADMHKCornerImage 37 = cornerAdjustmentImages (depthFiveADMHKEntry 37).shift := by
  decide +kernel

theorem depthFiveADMHKEntry38_checked : (depthFiveADMHKEntry 38).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage38_eq : depthFiveADMHKCornerImage 38 = cornerAdjustmentImages (depthFiveADMHKEntry 38).shift := by
  decide +kernel

theorem depthFiveADMHKEntry39_checked : (depthFiveADMHKEntry 39).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage39_eq : depthFiveADMHKCornerImage 39 = cornerAdjustmentImages (depthFiveADMHKEntry 39).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
