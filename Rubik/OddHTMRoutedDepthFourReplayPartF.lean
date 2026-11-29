module

public import Rubik.OddHTMRoutedDepthFourReplayBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourSeedBlock5_checked : checkDepthFourSeedBlock 5 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourPartialBlock5_checked : checkDepthFourPartialBlock 5 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
