module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry80_checked : (depthFiveADPBQEntry 80).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage80_eq : depthFiveADPBQCornerImage 80 = cornerAdjustmentImages (depthFiveADPBQEntry 80).shift := by
  decide +kernel

theorem depthFiveADPBQEntry81_checked : (depthFiveADPBQEntry 81).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage81_eq : depthFiveADPBQCornerImage 81 = cornerAdjustmentImages (depthFiveADPBQEntry 81).shift := by
  decide +kernel

theorem depthFiveADPBQEntry82_checked : (depthFiveADPBQEntry 82).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage82_eq : depthFiveADPBQCornerImage 82 = cornerAdjustmentImages (depthFiveADPBQEntry 82).shift := by
  decide +kernel

theorem depthFiveADPBQEntry83_checked : (depthFiveADPBQEntry 83).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage83_eq : depthFiveADPBQCornerImage 83 = cornerAdjustmentImages (depthFiveADPBQEntry 83).shift := by
  decide +kernel

theorem depthFiveADPBQEntry84_checked : (depthFiveADPBQEntry 84).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage84_eq : depthFiveADPBQCornerImage 84 = cornerAdjustmentImages (depthFiveADPBQEntry 84).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
