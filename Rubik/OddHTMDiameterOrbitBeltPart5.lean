module

public import Rubik.OddHTMDiameterOrbitBeltWitness
import Mathlib.Tactic

/-! Check a batch of exceptional projection triples and their witnesses. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Belts

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedFirst5 (i : Fin 16) :
    checkFirst ⟨(80 + i.val) % 124, Nat.mod_lt _ (by decide)⟩ = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedWitness5 (i : Fin 48) :
    checkWitness ⟨240 + i.val, by have := i.isLt; omega⟩ = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.DiameterOrbit.Belts
