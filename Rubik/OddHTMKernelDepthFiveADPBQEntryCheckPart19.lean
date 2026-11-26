module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry95_checked : (depthFiveADPBQEntry 95).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage95_eq : depthFiveADPBQCornerImage 95 = cornerAdjustmentImages (depthFiveADPBQEntry 95).shift := by
  decide +kernel

theorem depthFiveADPBQEntry96_checked : (depthFiveADPBQEntry 96).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage96_eq : depthFiveADPBQCornerImage 96 = cornerAdjustmentImages (depthFiveADPBQEntry 96).shift := by
  decide +kernel

theorem depthFiveADPBQEntry97_checked : (depthFiveADPBQEntry 97).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage97_eq : depthFiveADPBQCornerImage 97 = cornerAdjustmentImages (depthFiveADPBQEntry 97).shift := by
  decide +kernel

theorem depthFiveADPBQEntry98_checked : (depthFiveADPBQEntry 98).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage98_eq : depthFiveADPBQCornerImage 98 = cornerAdjustmentImages (depthFiveADPBQEntry 98).shift := by
  decide +kernel

theorem depthFiveADPBQEntry99_checked : (depthFiveADPBQEntry 99).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage99_eq : depthFiveADPBQCornerImage 99 = cornerAdjustmentImages (depthFiveADPBQEntry 99).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
