module

public import Rubik.OddHTMCornerAnchorReplay
import Mathlib.Tactic

/-! Check one group of recorded transitions and corner reachability layers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Checks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem predecessorY_checked (t : Fin 3) (b : Fin 70) :
    predecessorCheck (Fin.ofNat 9 (3 + t.val)) b = true := by
  fin_cases t <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem routesY_checked (t : Fin 3) :
    routeCheck (Fin.ofNat 9 (3 + t.val)) = true := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer5_checked (b : Fin 70) :
    checkedLayer 5 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer6_checked (b : Fin 70) :
    checkedLayer 6 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer7_checked (b : Fin 70) :
    checkedLayer 7 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.Checks
