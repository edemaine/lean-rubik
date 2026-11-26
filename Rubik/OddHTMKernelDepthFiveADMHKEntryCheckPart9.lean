module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry45_checked : (depthFiveADMHKEntry 45).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage45_eq : depthFiveADMHKCornerImage 45 = cornerAdjustmentImages (depthFiveADMHKEntry 45).shift := by
  decide +kernel

theorem depthFiveADMHKEntry46_checked : (depthFiveADMHKEntry 46).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage46_eq : depthFiveADMHKCornerImage 46 = cornerAdjustmentImages (depthFiveADMHKEntry 46).shift := by
  decide +kernel

theorem depthFiveADMHKEntry47_checked : (depthFiveADMHKEntry 47).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage47_eq : depthFiveADMHKCornerImage 47 = cornerAdjustmentImages (depthFiveADMHKEntry 47).shift := by
  decide +kernel

theorem depthFiveADMHKEntry48_checked : (depthFiveADMHKEntry 48).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage48_eq : depthFiveADMHKCornerImage 48 = cornerAdjustmentImages (depthFiveADMHKEntry 48).shift := by
  decide +kernel

theorem depthFiveADMHKEntry49_checked : (depthFiveADMHKEntry 49).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage49_eq : depthFiveADMHKCornerImage 49 = cornerAdjustmentImages (depthFiveADMHKEntry 49).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
