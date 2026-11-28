module

public import Rubik.OddHTMDiameterOrbit
import Mathlib.Tactic

/-! Replay one direct word per orbit that uses an exception to the two pair words. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

private def directBlock (block : Fin 36) : List Nat :=
  List.range' (32 * block.val) 32

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem directBlock_checked (block : Fin 36) :
    (directBlock block).all (fun i => checkDirect (Fin.ofNat 1149 i)) = true := by
  fin_cases block <;> decide +kernel

theorem directChecked (i : DirectIndex) : checkDirect i = true := by
  let block : Fin 36 := ⟨i.val / 32, by have := i.isLt; omega⟩
  have hm : i.val ∈ directBlock block := by
    simp only [directBlock, List.mem_range']
    refine ⟨i.val % 32, Nat.mod_lt _ (by decide), ?_⟩
    simpa only [block, one_mul] using (Nat.div_add_mod i.val 32).symm
  have h := List.all_eq_true.mp (directBlock_checked block) i.val hm
  have he : Fin.ofNat 1149 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rwa [he] at h

end Rubik.Cube.Odd.HTM.DiameterOrbit
