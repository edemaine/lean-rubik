module

public import Rubik.OddHTMCornerTwelveCore
import Mathlib.Tactic

/-! Check both alternate setups at the holes in the ten-turn layer. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked10 (b : Fin 70) : checkAlternatives 10 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked11 (b : Fin 70) : checkAlternatives 11 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
