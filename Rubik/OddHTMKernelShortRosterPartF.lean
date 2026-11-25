module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock20_checked : checkShortCosetBlock 640 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
