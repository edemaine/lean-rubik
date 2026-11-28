module

public import Rubik.OddHTMCornerElevenCore
import Mathlib.Tactic

/-! Packed coverage for one position of the oriented reference corner sticker. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Eleven

@[expose] def plan0 : Plan :=
  ⟨[], [⟨⟨[], []⟩, []⟩], #[], Vector.replicate 70 []⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem planChecked0 : checkPlan 0 plan0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem blockChecked0 (b : Fin 70) : checkBlock plan0 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.CornerAnchor.Eleven
