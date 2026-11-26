module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry15_checked : (depthFiveADMHKEntry 15).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage15_eq : depthFiveADMHKCornerImage 15 = cornerAdjustmentImages (depthFiveADMHKEntry 15).shift := by
  decide +kernel

theorem depthFiveADMHKEntry16_checked : (depthFiveADMHKEntry 16).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage16_eq : depthFiveADMHKCornerImage 16 = cornerAdjustmentImages (depthFiveADMHKEntry 16).shift := by
  decide +kernel

theorem depthFiveADMHKEntry17_checked : (depthFiveADMHKEntry 17).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage17_eq : depthFiveADMHKCornerImage 17 = cornerAdjustmentImages (depthFiveADMHKEntry 17).shift := by
  decide +kernel

theorem depthFiveADMHKEntry18_checked : (depthFiveADMHKEntry 18).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage18_eq : depthFiveADMHKCornerImage 18 = cornerAdjustmentImages (depthFiveADMHKEntry 18).shift := by
  decide +kernel

theorem depthFiveADMHKEntry19_checked : (depthFiveADMHKEntry 19).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage19_eq : depthFiveADMHKCornerImage 19 = cornerAdjustmentImages (depthFiveADMHKEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
