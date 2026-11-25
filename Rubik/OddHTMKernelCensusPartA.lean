module

public import Rubik.OddHTMKernelCensusData
import Mathlib.Tactic

/-! Verify the recorded counts for a block of symmetries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census0_checked : checkCensus 0 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
