module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry55_checked : (depthFiveADPBQEntry 55).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage55_eq : depthFiveADPBQCornerImage 55 = cornerAdjustmentImages (depthFiveADPBQEntry 55).shift := by
  decide +kernel

theorem depthFiveADPBQEntry56_checked : (depthFiveADPBQEntry 56).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage56_eq : depthFiveADPBQCornerImage 56 = cornerAdjustmentImages (depthFiveADPBQEntry 56).shift := by
  decide +kernel

theorem depthFiveADPBQEntry57_checked : (depthFiveADPBQEntry 57).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage57_eq : depthFiveADPBQCornerImage 57 = cornerAdjustmentImages (depthFiveADPBQEntry 57).shift := by
  decide +kernel

theorem depthFiveADPBQEntry58_checked : (depthFiveADPBQEntry 58).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage58_eq : depthFiveADPBQCornerImage 58 = cornerAdjustmentImages (depthFiveADPBQEntry 58).shift := by
  decide +kernel

theorem depthFiveADPBQEntry59_checked : (depthFiveADPBQEntry 59).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage59_eq : depthFiveADPBQCornerImage 59 = cornerAdjustmentImages (depthFiveADPBQEntry 59).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
