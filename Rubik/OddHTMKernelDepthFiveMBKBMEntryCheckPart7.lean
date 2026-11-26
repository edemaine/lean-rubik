module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry35_checked : (depthFiveMBKBMEntry 35).check depthFiveMBKBMBase = true := by
  decide +kernel

theorem depthFiveMBKBMCornerImage35_eq : depthFiveMBKBMCornerImage 35 = cornerAdjustmentImages (depthFiveMBKBMEntry 35).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
