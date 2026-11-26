module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry85_checked : (depthFiveADPBQEntry 85).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage85_eq : depthFiveADPBQCornerImage 85 = cornerAdjustmentImages (depthFiveADPBQEntry 85).shift := by
  decide +kernel

theorem depthFiveADPBQEntry86_checked : (depthFiveADPBQEntry 86).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage86_eq : depthFiveADPBQCornerImage 86 = cornerAdjustmentImages (depthFiveADPBQEntry 86).shift := by
  decide +kernel

theorem depthFiveADPBQEntry87_checked : (depthFiveADPBQEntry 87).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage87_eq : depthFiveADPBQCornerImage 87 = cornerAdjustmentImages (depthFiveADPBQEntry 87).shift := by
  decide +kernel

theorem depthFiveADPBQEntry88_checked : (depthFiveADPBQEntry 88).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage88_eq : depthFiveADPBQCornerImage 88 = cornerAdjustmentImages (depthFiveADPBQEntry 88).shift := by
  decide +kernel

theorem depthFiveADPBQEntry89_checked : (depthFiveADPBQEntry 89).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage89_eq : depthFiveADPBQCornerImage 89 = cornerAdjustmentImages (depthFiveADPBQEntry 89).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
