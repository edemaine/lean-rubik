module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry65_checked : (depthFiveADPBQEntry 65).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage65_eq : depthFiveADPBQCornerImage 65 = cornerAdjustmentImages (depthFiveADPBQEntry 65).shift := by
  decide +kernel

theorem depthFiveADPBQEntry66_checked : (depthFiveADPBQEntry 66).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage66_eq : depthFiveADPBQCornerImage 66 = cornerAdjustmentImages (depthFiveADPBQEntry 66).shift := by
  decide +kernel

theorem depthFiveADPBQEntry67_checked : (depthFiveADPBQEntry 67).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage67_eq : depthFiveADPBQCornerImage 67 = cornerAdjustmentImages (depthFiveADPBQEntry 67).shift := by
  decide +kernel

theorem depthFiveADPBQEntry68_checked : (depthFiveADPBQEntry 68).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage68_eq : depthFiveADPBQCornerImage 68 = cornerAdjustmentImages (depthFiveADPBQEntry 68).shift := by
  decide +kernel

theorem depthFiveADPBQEntry69_checked : (depthFiveADPBQEntry 69).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage69_eq : depthFiveADPBQCornerImage 69 = cornerAdjustmentImages (depthFiveADPBQEntry 69).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
