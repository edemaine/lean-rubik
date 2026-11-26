module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry80_checked : (depthFiveADMHQEntry 80).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage80_eq : depthFiveADMHQCornerImage 80 = cornerAdjustmentImages (depthFiveADMHQEntry 80).shift := by
  decide +kernel

theorem depthFiveADMHQEntry81_checked : (depthFiveADMHQEntry 81).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage81_eq : depthFiveADMHQCornerImage 81 = cornerAdjustmentImages (depthFiveADMHQEntry 81).shift := by
  decide +kernel

theorem depthFiveADMHQEntry82_checked : (depthFiveADMHQEntry 82).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage82_eq : depthFiveADMHQCornerImage 82 = cornerAdjustmentImages (depthFiveADMHQEntry 82).shift := by
  decide +kernel

theorem depthFiveADMHQEntry83_checked : (depthFiveADMHQEntry 83).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage83_eq : depthFiveADMHQCornerImage 83 = cornerAdjustmentImages (depthFiveADMHQEntry 83).shift := by
  decide +kernel

theorem depthFiveADMHQEntry84_checked : (depthFiveADMHQEntry 84).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage84_eq : depthFiveADMHQCornerImage 84 = cornerAdjustmentImages (depthFiveADMHQEntry 84).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
