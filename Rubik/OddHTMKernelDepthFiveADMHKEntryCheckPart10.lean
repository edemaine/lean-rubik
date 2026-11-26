module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry50_checked : (depthFiveADMHKEntry 50).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage50_eq : depthFiveADMHKCornerImage 50 = cornerAdjustmentImages (depthFiveADMHKEntry 50).shift := by
  decide +kernel

theorem depthFiveADMHKEntry51_checked : (depthFiveADMHKEntry 51).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage51_eq : depthFiveADMHKCornerImage 51 = cornerAdjustmentImages (depthFiveADMHKEntry 51).shift := by
  decide +kernel

theorem depthFiveADMHKEntry52_checked : (depthFiveADMHKEntry 52).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage52_eq : depthFiveADMHKCornerImage 52 = cornerAdjustmentImages (depthFiveADMHKEntry 52).shift := by
  decide +kernel

theorem depthFiveADMHKEntry53_checked : (depthFiveADMHKEntry 53).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage53_eq : depthFiveADMHKCornerImage 53 = cornerAdjustmentImages (depthFiveADMHKEntry 53).shift := by
  decide +kernel

theorem depthFiveADMHKEntry54_checked : (depthFiveADMHKEntry 54).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage54_eq : depthFiveADMHKCornerImage 54 = cornerAdjustmentImages (depthFiveADMHKEntry 54).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
