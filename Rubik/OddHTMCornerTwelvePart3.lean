module

public import Rubik.OddHTMCornerTwelveCore
import Mathlib.Tactic

/-! Check both alternate setups at the holes in the ten-turn layer. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked12 (b : Fin 70) : checkAlternatives 12 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem alternativesChecked16 (b : Fin 70) : checkAlternatives 16 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
