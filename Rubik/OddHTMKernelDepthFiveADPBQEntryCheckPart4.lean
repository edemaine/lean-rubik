module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry20_checked : (depthFiveADPBQEntry 20).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage20_eq : depthFiveADPBQCornerImage 20 = cornerAdjustmentImages (depthFiveADPBQEntry 20).shift := by
  decide +kernel

theorem depthFiveADPBQEntry21_checked : (depthFiveADPBQEntry 21).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage21_eq : depthFiveADPBQCornerImage 21 = cornerAdjustmentImages (depthFiveADPBQEntry 21).shift := by
  decide +kernel

theorem depthFiveADPBQEntry22_checked : (depthFiveADPBQEntry 22).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage22_eq : depthFiveADPBQCornerImage 22 = cornerAdjustmentImages (depthFiveADPBQEntry 22).shift := by
  decide +kernel

theorem depthFiveADPBQEntry23_checked : (depthFiveADPBQEntry 23).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage23_eq : depthFiveADPBQCornerImage 23 = cornerAdjustmentImages (depthFiveADPBQEntry 23).shift := by
  decide +kernel

theorem depthFiveADPBQEntry24_checked : (depthFiveADPBQEntry 24).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage24_eq : depthFiveADPBQCornerImage 24 = cornerAdjustmentImages (depthFiveADPBQEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
