module

public import Rubik.OddHTMDiameterEndgameNineteenCheck
import Mathlib.Tactic

/-! Replay a batch of nineteen-turn endgame witnesses and legacy routes. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortBatch48 (i : Fin 16) :
    checkShortBlock (Fin.ofNat 887 (768 + i.val)) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oldBatch48 (i : Fin 4) :
    checkOldBlock (Fin.ofNat 193 (192 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen
