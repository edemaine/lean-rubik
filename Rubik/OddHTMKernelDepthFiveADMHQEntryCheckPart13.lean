module

public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHQEntry65_checked : (depthFiveADMHQEntry 65).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage65_eq : depthFiveADMHQCornerImage 65 = cornerAdjustmentImages (depthFiveADMHQEntry 65).shift := by
  decide +kernel

theorem depthFiveADMHQEntry66_checked : (depthFiveADMHQEntry 66).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage66_eq : depthFiveADMHQCornerImage 66 = cornerAdjustmentImages (depthFiveADMHQEntry 66).shift := by
  decide +kernel

theorem depthFiveADMHQEntry67_checked : (depthFiveADMHQEntry 67).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage67_eq : depthFiveADMHQCornerImage 67 = cornerAdjustmentImages (depthFiveADMHQEntry 67).shift := by
  decide +kernel

theorem depthFiveADMHQEntry68_checked : (depthFiveADMHQEntry 68).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage68_eq : depthFiveADMHQCornerImage 68 = cornerAdjustmentImages (depthFiveADMHQEntry 68).shift := by
  decide +kernel

theorem depthFiveADMHQEntry69_checked : (depthFiveADMHQEntry 69).check depthFiveADMHQBase = true := by
  decide +kernel

theorem depthFiveADMHQCornerImage69_eq : depthFiveADMHQCornerImage 69 = cornerAdjustmentImages (depthFiveADMHQEntry 69).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
