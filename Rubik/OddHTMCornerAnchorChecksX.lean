module

public import Rubik.OddHTMCornerAnchorReplay
import Mathlib.Tactic

/-! Check one group of recorded transitions and corner reachability layers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Checks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem predecessorX_checked (t : Fin 3) (b : Fin 70) :
    predecessorCheck (Fin.ofNat 9 (0 + t.val)) b = true := by
  fin_cases t <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem routesX_checked (t : Fin 3) :
    routeCheck (Fin.ofNat 9 (0 + t.val)) = true := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer0_checked (b : Fin 70) :
    checkedLayer 0 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer1_checked (b : Fin 70) :
    checkedLayer 1 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer2_checked (b : Fin 70) :
    checkedLayer 2 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer3_checked (b : Fin 70) :
    checkedLayer 3 b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem anchorLayer4_checked (b : Fin 70) :
    checkedLayer 4 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.Checks
