module

public import Rubik.OddHTMRoutedPhase17SeedBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem phase17SeedBlock2_checked : checkStoredPhase17SeedBlock 2 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem phase17SeedBlock3_checked : checkStoredPhase17SeedBlock 3 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
