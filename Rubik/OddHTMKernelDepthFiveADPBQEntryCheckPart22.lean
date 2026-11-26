module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry110_checked : (depthFiveADPBQEntry 110).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage110_eq : depthFiveADPBQCornerImage 110 = cornerAdjustmentImages (depthFiveADPBQEntry 110).shift := by
  decide +kernel

theorem depthFiveADPBQEntry111_checked : (depthFiveADPBQEntry 111).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage111_eq : depthFiveADPBQCornerImage 111 = cornerAdjustmentImages (depthFiveADPBQEntry 111).shift := by
  decide +kernel

theorem depthFiveADPBQEntry112_checked : (depthFiveADPBQEntry 112).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage112_eq : depthFiveADPBQCornerImage 112 = cornerAdjustmentImages (depthFiveADPBQEntry 112).shift := by
  decide +kernel

theorem depthFiveADPBQEntry113_checked : (depthFiveADPBQEntry 113).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage113_eq : depthFiveADPBQCornerImage 113 = cornerAdjustmentImages (depthFiveADPBQEntry 113).shift := by
  decide +kernel

theorem depthFiveADPBQEntry114_checked : (depthFiveADPBQEntry 114).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage114_eq : depthFiveADPBQCornerImage 114 = cornerAdjustmentImages (depthFiveADPBQEntry 114).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
