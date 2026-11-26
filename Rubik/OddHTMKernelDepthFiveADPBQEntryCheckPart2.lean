module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry10_checked : (depthFiveADPBQEntry 10).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage10_eq : depthFiveADPBQCornerImage 10 = cornerAdjustmentImages (depthFiveADPBQEntry 10).shift := by
  decide +kernel

theorem depthFiveADPBQEntry11_checked : (depthFiveADPBQEntry 11).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage11_eq : depthFiveADPBQCornerImage 11 = cornerAdjustmentImages (depthFiveADPBQEntry 11).shift := by
  decide +kernel

theorem depthFiveADPBQEntry12_checked : (depthFiveADPBQEntry 12).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage12_eq : depthFiveADPBQCornerImage 12 = cornerAdjustmentImages (depthFiveADPBQEntry 12).shift := by
  decide +kernel

theorem depthFiveADPBQEntry13_checked : (depthFiveADPBQEntry 13).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage13_eq : depthFiveADPBQCornerImage 13 = cornerAdjustmentImages (depthFiveADPBQEntry 13).shift := by
  decide +kernel

theorem depthFiveADPBQEntry14_checked : (depthFiveADPBQEntry 14).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage14_eq : depthFiveADPBQCornerImage 14 = cornerAdjustmentImages (depthFiveADPBQEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
