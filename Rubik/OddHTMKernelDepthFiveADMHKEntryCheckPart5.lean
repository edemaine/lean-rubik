module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry25_checked : (depthFiveADMHKEntry 25).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage25_eq : depthFiveADMHKCornerImage 25 = cornerAdjustmentImages (depthFiveADMHKEntry 25).shift := by
  decide +kernel

theorem depthFiveADMHKEntry26_checked : (depthFiveADMHKEntry 26).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage26_eq : depthFiveADMHKCornerImage 26 = cornerAdjustmentImages (depthFiveADMHKEntry 26).shift := by
  decide +kernel

theorem depthFiveADMHKEntry27_checked : (depthFiveADMHKEntry 27).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage27_eq : depthFiveADMHKCornerImage 27 = cornerAdjustmentImages (depthFiveADMHKEntry 27).shift := by
  decide +kernel

theorem depthFiveADMHKEntry28_checked : (depthFiveADMHKEntry 28).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage28_eq : depthFiveADMHKCornerImage 28 = cornerAdjustmentImages (depthFiveADMHKEntry 28).shift := by
  decide +kernel

theorem depthFiveADMHKEntry29_checked : (depthFiveADMHKEntry 29).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage29_eq : depthFiveADMHKCornerImage 29 = cornerAdjustmentImages (depthFiveADMHKEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
