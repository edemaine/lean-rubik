module

public import Rubik.OddHTMDiameterOrbitPart0
public import Rubik.OddHTMDiameterOrbitPart1
public import Rubik.OddHTMDiameterOrbitPart2
public import Rubik.OddHTMDiameterOrbitPart3
public import Rubik.OddHTMDiameterOrbitPart4
public import Rubik.OddHTMDiameterOrbitPart5
public import Rubik.OddHTMDiameterOrbitPart6
public import Rubik.OddHTMDiameterOrbitPart7
public import Rubik.OddHTMDiameterOrbitPart8
public import Rubik.OddHTMDiameterOrbitPart9
public import Rubik.OddHTMDiameterOrbitPart10
public import Rubik.OddHTMDiameterOrbitPart11
public import Rubik.OddHTMDiameterOrbitPart12
public import Rubik.OddHTMDiameterOrbitPart13
public import Rubik.OddHTMDiameterOrbitPart14
public import Rubik.OddHTMDiameterOrbitPart15
public import Rubik.OddHTMDiameterOrbitPart16
import Mathlib.Tactic

/-! Collect the checks of one direct word per orbit. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

private theorem directBlock_checked (batch : Fin 17) (offset : Fin 8) :
    checkDirectBlock (8 * batch.val + offset.val) = true := by
  fin_cases batch
  · exact directBlockChecked0 offset
  · exact directBlockChecked1 offset
  · exact directBlockChecked2 offset
  · exact directBlockChecked3 offset
  · exact directBlockChecked4 offset
  · exact directBlockChecked5 offset
  · exact directBlockChecked6 offset
  · exact directBlockChecked7 offset
  · exact directBlockChecked8 offset
  · exact directBlockChecked9 offset
  · exact directBlockChecked10 offset
  · exact directBlockChecked11 offset
  · exact directBlockChecked12 offset
  · exact directBlockChecked13 offset
  · exact directBlockChecked14 offset
  · exact directBlockChecked15 offset
  · exact directBlockChecked16 offset

theorem directChecked (i : DirectIndex) : checkDirect i = true := by
  let block := i.val / 32
  let batch : Fin 17 := ⟨block / 8, by dsimp [block]; have := i.isLt; omega⟩
  let offset : Fin 8 := Fin.ofNat 8 block
  have hb : 8 * batch.val + offset.val = block := Nat.div_add_mod _ _
  have h := directBlock_checked batch offset
  rw [hb] at h
  change (directBlock block).all (fun k => checkDirect (Fin.ofNat 4270 k)) = true at h
  have hm : i.val ∈ directBlock block := by
    simp only [directBlock, List.mem_range']
    refine ⟨i.val % 32, Nat.mod_lt _ (by decide), ?_⟩
    simpa only [block, one_mul] using (Nat.div_add_mod i.val 32).symm
  have hc := List.all_eq_true.mp h i.val hm
  have he : Fin.ofNat 4270 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rwa [he] at hc

end Rubik.Cube.Odd.HTM.DiameterOrbit
