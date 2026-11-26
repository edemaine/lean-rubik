module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry25_checked : (depthFiveADMHQEntry 25).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage25_eq : depthFiveADMHQCornerImage 25 = cornerAdjustmentImages (depthFiveADMHQEntry 25).shift := by
  decide +kernel

theorem depthFiveADMHQEntry26_checked : (depthFiveADMHQEntry 26).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage26_eq : depthFiveADMHQCornerImage 26 = cornerAdjustmentImages (depthFiveADMHQEntry 26).shift := by
  decide +kernel

theorem depthFiveADMHQEntry27_checked : (depthFiveADMHQEntry 27).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage27_eq : depthFiveADMHQCornerImage 27 = cornerAdjustmentImages (depthFiveADMHQEntry 27).shift := by
  decide +kernel

theorem depthFiveADMHQEntry28_checked : (depthFiveADMHQEntry 28).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage28_eq : depthFiveADMHQCornerImage 28 = cornerAdjustmentImages (depthFiveADMHQEntry 28).shift := by
  decide +kernel

theorem depthFiveADMHQEntry29_checked : (depthFiveADMHQEntry 29).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage29_eq : depthFiveADMHQCornerImage 29 = cornerAdjustmentImages (depthFiveADMHQEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
