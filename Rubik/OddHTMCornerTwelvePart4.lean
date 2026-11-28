module

public import Rubik.OddHTMCornerTwelveCore
import Mathlib.Tactic

/-! Check both alternate setups at the holes in the ten-turn layer. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked17 (b : Fin 70) : checkAlternatives 17 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked19 (b : Fin 70) : checkAlternatives 19 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
