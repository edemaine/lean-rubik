module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry35_checked : (depthFiveADPBQEntry 35).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage35_eq : depthFiveADPBQCornerImage 35 = cornerAdjustmentImages (depthFiveADPBQEntry 35).shift := by
  decide +kernel

theorem depthFiveADPBQEntry36_checked : (depthFiveADPBQEntry 36).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage36_eq : depthFiveADPBQCornerImage 36 = cornerAdjustmentImages (depthFiveADPBQEntry 36).shift := by
  decide +kernel

theorem depthFiveADPBQEntry37_checked : (depthFiveADPBQEntry 37).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage37_eq : depthFiveADPBQCornerImage 37 = cornerAdjustmentImages (depthFiveADPBQEntry 37).shift := by
  decide +kernel

theorem depthFiveADPBQEntry38_checked : (depthFiveADPBQEntry 38).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage38_eq : depthFiveADPBQCornerImage 38 = cornerAdjustmentImages (depthFiveADPBQEntry 38).shift := by
  decide +kernel

theorem depthFiveADPBQEntry39_checked : (depthFiveADPBQEntry 39).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage39_eq : depthFiveADPBQCornerImage 39 = cornerAdjustmentImages (depthFiveADPBQEntry 39).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
