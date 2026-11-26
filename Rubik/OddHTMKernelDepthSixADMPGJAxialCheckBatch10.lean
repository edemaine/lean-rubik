module

public import Rubik.OddHTMKernelDepthSixADMPGJAxialRepresentativeData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

theorem depthSixADMPGJAxialBatch10_checked : depthSixADMPGJAxialBatchCheck 10 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
