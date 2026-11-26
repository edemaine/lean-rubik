module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry45_checked : (depthFiveADPBQEntry 45).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage45_eq : depthFiveADPBQCornerImage 45 = cornerAdjustmentImages (depthFiveADPBQEntry 45).shift := by
  decide +kernel

theorem depthFiveADPBQEntry46_checked : (depthFiveADPBQEntry 46).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage46_eq : depthFiveADPBQCornerImage 46 = cornerAdjustmentImages (depthFiveADPBQEntry 46).shift := by
  decide +kernel

theorem depthFiveADPBQEntry47_checked : (depthFiveADPBQEntry 47).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage47_eq : depthFiveADPBQCornerImage 47 = cornerAdjustmentImages (depthFiveADPBQEntry 47).shift := by
  decide +kernel

theorem depthFiveADPBQEntry48_checked : (depthFiveADPBQEntry 48).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage48_eq : depthFiveADPBQCornerImage 48 = cornerAdjustmentImages (depthFiveADPBQEntry 48).shift := by
  decide +kernel

theorem depthFiveADPBQEntry49_checked : (depthFiveADPBQEntry 49).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage49_eq : depthFiveADPBQCornerImage 49 = cornerAdjustmentImages (depthFiveADPBQEntry 49).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
