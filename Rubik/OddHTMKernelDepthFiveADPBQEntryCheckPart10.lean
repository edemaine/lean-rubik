module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry50_checked : (depthFiveADPBQEntry 50).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage50_eq : depthFiveADPBQCornerImage 50 = cornerAdjustmentImages (depthFiveADPBQEntry 50).shift := by
  decide +kernel

theorem depthFiveADPBQEntry51_checked : (depthFiveADPBQEntry 51).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage51_eq : depthFiveADPBQCornerImage 51 = cornerAdjustmentImages (depthFiveADPBQEntry 51).shift := by
  decide +kernel

theorem depthFiveADPBQEntry52_checked : (depthFiveADPBQEntry 52).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage52_eq : depthFiveADPBQCornerImage 52 = cornerAdjustmentImages (depthFiveADPBQEntry 52).shift := by
  decide +kernel

theorem depthFiveADPBQEntry53_checked : (depthFiveADPBQEntry 53).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage53_eq : depthFiveADPBQCornerImage 53 = cornerAdjustmentImages (depthFiveADPBQEntry 53).shift := by
  decide +kernel

theorem depthFiveADPBQEntry54_checked : (depthFiveADPBQEntry 54).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage54_eq : depthFiveADPBQCornerImage 54 = cornerAdjustmentImages (depthFiveADPBQEntry 54).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
