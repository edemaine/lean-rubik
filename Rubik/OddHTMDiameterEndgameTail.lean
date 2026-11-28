module

public import Rubik.OddHTMDiameterEndgame
import Mathlib.Tactic

/-! Check the cached permutations and lengths of the final four edge levels. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

private def tailBlock (block : Fin 30) : List Nat := List.range' (32 * block.val) 32

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem tailBlock_checked (block : Fin 30) :
    (tailBlock block).all (fun i => checkTail (Fin.ofNat 960 i)) = true := by
  fin_cases block <;> decide +kernel

theorem tailChecked (i : TailIndex) : checkTail i = true := by
  let block : Fin 30 := ⟨i.val / 32, by have := i.isLt; omega⟩
  have hm : i.val ∈ tailBlock block := by
    simp only [tailBlock, List.mem_range']
    refine ⟨i.val % 32, Nat.mod_lt _ (by decide), ?_⟩
    simpa only [block, one_mul] using (Nat.div_add_mod i.val 32).symm
  have h := List.all_eq_true.mp (tailBlock_checked block) i.val hm
  have he : Fin.ofNat 960 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rwa [he] at h

end Rubik.Cube.Odd.HTM.DiameterEndgame
