module

public import Rubik.OddHTMKernelFourTurnRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem fourTurnHints13_checked (b : Fin 18) : checkFourTurnHints 13 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
