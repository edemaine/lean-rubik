module

public import Rubik.OddHTMDiameterEndgameNineteenCheck
import Mathlib.Tactic

/-! Replay a batch of nineteen-turn endgame witnesses and legacy routes. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortBatch51 (i : Fin 16) :
    checkShortBlock (Fin.ofNat 887 (816 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen
