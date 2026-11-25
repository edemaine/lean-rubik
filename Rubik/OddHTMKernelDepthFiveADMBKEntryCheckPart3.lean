module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry15_checked : (depthFiveADMBKEntry 15).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage15_eq : depthFiveADMBKCornerImage 15 = cornerAdjustmentImages (depthFiveADMBKEntry 15).shift := by
  decide +kernel

theorem depthFiveADMBKEntry16_checked : (depthFiveADMBKEntry 16).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage16_eq : depthFiveADMBKCornerImage 16 = cornerAdjustmentImages (depthFiveADMBKEntry 16).shift := by
  decide +kernel

theorem depthFiveADMBKEntry17_checked : (depthFiveADMBKEntry 17).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage17_eq : depthFiveADMBKCornerImage 17 = cornerAdjustmentImages (depthFiveADMBKEntry 17).shift := by
  decide +kernel

theorem depthFiveADMBKEntry18_checked : (depthFiveADMBKEntry 18).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage18_eq : depthFiveADMBKCornerImage 18 = cornerAdjustmentImages (depthFiveADMBKEntry 18).shift := by
  decide +kernel

theorem depthFiveADMBKEntry19_checked : (depthFiveADMBKEntry 19).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage19_eq : depthFiveADMBKCornerImage 19 = cornerAdjustmentImages (depthFiveADMBKEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
