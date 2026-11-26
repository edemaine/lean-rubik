module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry75_checked : (depthFiveADPBQEntry 75).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage75_eq : depthFiveADPBQCornerImage 75 = cornerAdjustmentImages (depthFiveADPBQEntry 75).shift := by
  decide +kernel

theorem depthFiveADPBQEntry76_checked : (depthFiveADPBQEntry 76).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage76_eq : depthFiveADPBQCornerImage 76 = cornerAdjustmentImages (depthFiveADPBQEntry 76).shift := by
  decide +kernel

theorem depthFiveADPBQEntry77_checked : (depthFiveADPBQEntry 77).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage77_eq : depthFiveADPBQCornerImage 77 = cornerAdjustmentImages (depthFiveADPBQEntry 77).shift := by
  decide +kernel

theorem depthFiveADPBQEntry78_checked : (depthFiveADPBQEntry 78).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage78_eq : depthFiveADPBQCornerImage 78 = cornerAdjustmentImages (depthFiveADPBQEntry 78).shift := by
  decide +kernel

theorem depthFiveADPBQEntry79_checked : (depthFiveADPBQEntry 79).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage79_eq : depthFiveADPBQCornerImage 79 = cornerAdjustmentImages (depthFiveADPBQEntry 79).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
