module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry25_checked : (depthFiveADPBQEntry 25).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage25_eq : depthFiveADPBQCornerImage 25 = cornerAdjustmentImages (depthFiveADPBQEntry 25).shift := by
  decide +kernel

theorem depthFiveADPBQEntry26_checked : (depthFiveADPBQEntry 26).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage26_eq : depthFiveADPBQCornerImage 26 = cornerAdjustmentImages (depthFiveADPBQEntry 26).shift := by
  decide +kernel

theorem depthFiveADPBQEntry27_checked : (depthFiveADPBQEntry 27).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage27_eq : depthFiveADPBQCornerImage 27 = cornerAdjustmentImages (depthFiveADPBQEntry 27).shift := by
  decide +kernel

theorem depthFiveADPBQEntry28_checked : (depthFiveADPBQEntry 28).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage28_eq : depthFiveADPBQCornerImage 28 = cornerAdjustmentImages (depthFiveADPBQEntry 28).shift := by
  decide +kernel

theorem depthFiveADPBQEntry29_checked : (depthFiveADPBQEntry 29).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage29_eq : depthFiveADPBQCornerImage 29 = cornerAdjustmentImages (depthFiveADPBQEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
