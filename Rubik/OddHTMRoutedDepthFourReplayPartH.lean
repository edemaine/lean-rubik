module

public import Rubik.OddHTMRoutedDepthFourReplayBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourSeedBlock7_checked : checkDepthFourSeedBlock 7 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthFourPartialBlock7_checked : checkDepthFourPartialBlock 7 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
