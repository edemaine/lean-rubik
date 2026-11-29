module

public import Rubik.OddHTMRoutedDepthFourReplayBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourSeedBlock3_checked : checkDepthFourSeedBlock 3 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourPartialBlock3_checked : checkDepthFourPartialBlock 3 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
