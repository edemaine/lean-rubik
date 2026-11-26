module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry25_checked : (depthFiveADMHPEntry 25).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage25_eq : depthFiveADMHPCornerImage 25 = cornerAdjustmentImages (depthFiveADMHPEntry 25).shift := by
  decide +kernel

theorem depthFiveADMHPEntry26_checked : (depthFiveADMHPEntry 26).check depthFiveADMHPBase = true := by
  decide +kernel

theorem depthFiveADMHPCornerImage26_eq : depthFiveADMHPCornerImage 26 = cornerAdjustmentImages (depthFiveADMHPEntry 26).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
