module

public import Rubik.OddHTMKernelDepthSixADMBHOAxialRepresentativeData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

theorem depthSixADMBHOAxialBatch20_checked : depthSixADMBHOAxialBatchCheck 20 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
