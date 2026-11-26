module

public import Rubik.OddHTMKernelDepthSixADMPGJEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem admpgjEntryBatch11_checked : checkADMPGJEntryBatch 11 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
