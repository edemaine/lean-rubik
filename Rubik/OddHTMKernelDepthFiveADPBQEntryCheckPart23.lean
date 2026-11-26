module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry115_checked : (depthFiveADPBQEntry 115).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage115_eq : depthFiveADPBQCornerImage 115 = cornerAdjustmentImages (depthFiveADPBQEntry 115).shift := by
  decide +kernel

theorem depthFiveADPBQEntry116_checked : (depthFiveADPBQEntry 116).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage116_eq : depthFiveADPBQCornerImage 116 = cornerAdjustmentImages (depthFiveADPBQEntry 116).shift := by
  decide +kernel

theorem depthFiveADPBQEntry117_checked : (depthFiveADPBQEntry 117).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage117_eq : depthFiveADPBQCornerImage 117 = cornerAdjustmentImages (depthFiveADPBQEntry 117).shift := by
  decide +kernel

theorem depthFiveADPBQEntry118_checked : (depthFiveADPBQEntry 118).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage118_eq : depthFiveADPBQCornerImage 118 = cornerAdjustmentImages (depthFiveADPBQEntry 118).shift := by
  decide +kernel

theorem depthFiveADPBQEntry119_checked : (depthFiveADPBQEntry 119).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage119_eq : depthFiveADPBQCornerImage 119 = cornerAdjustmentImages (depthFiveADPBQEntry 119).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
