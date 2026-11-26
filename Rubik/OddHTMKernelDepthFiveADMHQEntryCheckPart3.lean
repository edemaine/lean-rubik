module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry15_checked : (depthFiveADMHQEntry 15).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage15_eq : depthFiveADMHQCornerImage 15 = cornerAdjustmentImages (depthFiveADMHQEntry 15).shift := by
  decide +kernel

theorem depthFiveADMHQEntry16_checked : (depthFiveADMHQEntry 16).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage16_eq : depthFiveADMHQCornerImage 16 = cornerAdjustmentImages (depthFiveADMHQEntry 16).shift := by
  decide +kernel

theorem depthFiveADMHQEntry17_checked : (depthFiveADMHQEntry 17).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage17_eq : depthFiveADMHQCornerImage 17 = cornerAdjustmentImages (depthFiveADMHQEntry 17).shift := by
  decide +kernel

theorem depthFiveADMHQEntry18_checked : (depthFiveADMHQEntry 18).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage18_eq : depthFiveADMHQCornerImage 18 = cornerAdjustmentImages (depthFiveADMHQEntry 18).shift := by
  decide +kernel

theorem depthFiveADMHQEntry19_checked : (depthFiveADMHQEntry 19).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage19_eq : depthFiveADMHQCornerImage 19 = cornerAdjustmentImages (depthFiveADMHQEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
