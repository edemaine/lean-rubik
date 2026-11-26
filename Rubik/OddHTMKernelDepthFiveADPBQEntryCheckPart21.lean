module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry105_checked : (depthFiveADPBQEntry 105).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage105_eq : depthFiveADPBQCornerImage 105 = cornerAdjustmentImages (depthFiveADPBQEntry 105).shift := by
  decide +kernel

theorem depthFiveADPBQEntry106_checked : (depthFiveADPBQEntry 106).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage106_eq : depthFiveADPBQCornerImage 106 = cornerAdjustmentImages (depthFiveADPBQEntry 106).shift := by
  decide +kernel

theorem depthFiveADPBQEntry107_checked : (depthFiveADPBQEntry 107).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage107_eq : depthFiveADPBQCornerImage 107 = cornerAdjustmentImages (depthFiveADPBQEntry 107).shift := by
  decide +kernel

theorem depthFiveADPBQEntry108_checked : (depthFiveADPBQEntry 108).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage108_eq : depthFiveADPBQCornerImage 108 = cornerAdjustmentImages (depthFiveADPBQEntry 108).shift := by
  decide +kernel

theorem depthFiveADPBQEntry109_checked : (depthFiveADPBQEntry 109).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage109_eq : depthFiveADPBQCornerImage 109 = cornerAdjustmentImages (depthFiveADPBQEntry 109).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
