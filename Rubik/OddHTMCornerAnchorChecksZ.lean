module

public import Rubik.OddHTMCornerAnchorReplay
import Mathlib.Tactic

/-! Check one group of recorded transitions and corner reachability layers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Checks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem predecessorZ_checked (t : Fin 3) (b : Fin 70) :
    predecessorCheck (Fin.ofNat 9 (6 + t.val)) b = true := by
  fin_cases t <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem routesZ_checked (t : Fin 3) :
    routeCheck (Fin.ofNat 9 (6 + t.val)) = true := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer8_checked (b : Fin 70) :
    checkedLayer 8 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer9_checked (b : Fin 70) :
    checkedLayer 9 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer10_checked (b : Fin 70) :
    checkedLayer 10 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.Checks
