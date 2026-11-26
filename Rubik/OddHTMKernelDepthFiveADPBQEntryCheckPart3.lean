module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry15_checked : (depthFiveADPBQEntry 15).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage15_eq : depthFiveADPBQCornerImage 15 = cornerAdjustmentImages (depthFiveADPBQEntry 15).shift := by
  decide +kernel

theorem depthFiveADPBQEntry16_checked : (depthFiveADPBQEntry 16).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage16_eq : depthFiveADPBQCornerImage 16 = cornerAdjustmentImages (depthFiveADPBQEntry 16).shift := by
  decide +kernel

theorem depthFiveADPBQEntry17_checked : (depthFiveADPBQEntry 17).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage17_eq : depthFiveADPBQCornerImage 17 = cornerAdjustmentImages (depthFiveADPBQEntry 17).shift := by
  decide +kernel

theorem depthFiveADPBQEntry18_checked : (depthFiveADPBQEntry 18).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage18_eq : depthFiveADPBQCornerImage 18 = cornerAdjustmentImages (depthFiveADPBQEntry 18).shift := by
  decide +kernel

theorem depthFiveADPBQEntry19_checked : (depthFiveADPBQEntry 19).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage19_eq : depthFiveADPBQCornerImage 19 = cornerAdjustmentImages (depthFiveADPBQEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
