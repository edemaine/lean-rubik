module

public import Rubik.OddHTMSuperflipPrefixReplay
import Mathlib.Tactic

/-! Check the recorded branches for one set of second turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem superflipPrefix0C_checked (t₁ : Fin 6) (t₂ : Fin 18) :
    checkSecond 0 (Fin.ofNat 18 (12 + t₁.val)) t₂ = true := by
  fin_cases t₁ <;> fin_cases t₂ <;> decide +kernel

end Rubik.Cube.Odd.HTM.EdgeEleven
