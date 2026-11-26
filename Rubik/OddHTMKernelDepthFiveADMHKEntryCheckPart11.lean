module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry55_checked : (depthFiveADMHKEntry 55).check depthFiveADMHKBase = true := by
  decide +kernel

theorem depthFiveADMHKCornerImage55_eq : depthFiveADMHKCornerImage 55 = cornerAdjustmentImages (depthFiveADMHKEntry 55).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
