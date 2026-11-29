module

public import Rubik.OddHTMRoutedPhase17SeedBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem phase17SeedBlock0_checked : checkStoredPhase17SeedBlock 0 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem phase17SeedBlock1_checked : checkStoredPhase17SeedBlock 1 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
