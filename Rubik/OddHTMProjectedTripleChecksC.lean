module

public import Rubik.OddHTMProjectedTriples
import Mathlib.Tactic

/-! Replay one group of projection routes and short reachability packets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem projectionRoutesC_checked (t : Fin 4) (k : Fin 24) :
    checkTripleRoute (Fin.ofNat 18 (10 + t.val)) k = true := by
  fin_cases t <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem projectionPacketsC_checked (b : Fin 160) : checkSmallBudget 2 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.EdgeEleven
