module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry25_checked : (depthFiveADMBKEntry 25).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage25_eq : depthFiveADMBKCornerImage 25 = cornerAdjustmentImages (depthFiveADMBKEntry 25).shift := by
  decide +kernel

theorem depthFiveADMBKEntry26_checked : (depthFiveADMBKEntry 26).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage26_eq : depthFiveADMBKCornerImage 26 = cornerAdjustmentImages (depthFiveADMBKEntry 26).shift := by
  decide +kernel

theorem depthFiveADMBKEntry27_checked : (depthFiveADMBKEntry 27).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage27_eq : depthFiveADMBKCornerImage 27 = cornerAdjustmentImages (depthFiveADMBKEntry 27).shift := by
  decide +kernel

theorem depthFiveADMBKEntry28_checked : (depthFiveADMBKEntry 28).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage28_eq : depthFiveADMBKCornerImage 28 = cornerAdjustmentImages (depthFiveADMBKEntry 28).shift := by
  decide +kernel

theorem depthFiveADMBKEntry29_checked : (depthFiveADMBKEntry 29).check depthFiveADMBKBase = true := by
  decide +kernel

theorem depthFiveADMBKCornerImage29_eq : depthFiveADMBKCornerImage 29 = cornerAdjustmentImages (depthFiveADMBKEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
