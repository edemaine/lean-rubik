module

public import Rubik.OddHTMKernelDepthSixMHKEBPAxialRepresentativeData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

theorem depthSixMHKEBPAxialBatch14_checked : depthSixMHKEBPAxialBatchCheck 14 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
