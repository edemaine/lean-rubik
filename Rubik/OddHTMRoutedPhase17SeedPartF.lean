module

public import Rubik.OddHTMRoutedPhase17SeedBlocks
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem phase17SeedBlock10_checked : checkStoredPhase17SeedBlock 10 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
