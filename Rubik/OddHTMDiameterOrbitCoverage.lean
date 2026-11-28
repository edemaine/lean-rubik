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

/-! Collect the checked edge routes and validate the cached second-pair images. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

private def rightBlock (block : Fin 12) : List Nat :=
  List.range' (32 * block.val) 32

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rightBlock_checked (block : Fin 12) :
    (rightBlock block).all (fun i => checkRight (Fin.ofNat 360 i)) = true := by
  fin_cases block <;> decide +kernel

theorem rightChecked (i : RightIndex) : checkRight i = true := by
  let block : Fin 12 := ⟨i.val / 32, by have := i.isLt; omega⟩
  have hm : i.val ∈ rightBlock block := by
    simp only [rightBlock, List.mem_range']
    refine ⟨i.val % 32, Nat.mod_lt _ (by decide), ?_⟩
    simpa only [block, one_mul] using (Nat.div_add_mod i.val 32).symm
  have h := List.all_eq_true.mp (rightBlock_checked block) i.val hm
  have he : Fin.ofNat 360 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rwa [he] at h

private theorem checkedBlock (block : Fin 17) (offset : Nat) (ho : offset < 32)
    (h : 32 * block.val + offset < 528) :
    ∃ row, checkLeft ⟨32 * block.val + offset, h⟩ = true ∧
      checkRow ⟨32 * block.val + offset, h⟩ row = true := by
  fin_cases block
  · exact checkedBlock0 ⟨offset, ho⟩
  · exact checkedBlock1 ⟨offset, ho⟩
  · exact checkedBlock2 ⟨offset, ho⟩
  · exact checkedBlock3 ⟨offset, ho⟩
  · exact checkedBlock4 ⟨offset, ho⟩
  · exact checkedBlock5 ⟨offset, ho⟩
  · exact checkedBlock6 ⟨offset, ho⟩
  · exact checkedBlock7 ⟨offset, ho⟩
  · exact checkedBlock8 ⟨offset, ho⟩
  · exact checkedBlock9 ⟨offset, ho⟩
  · exact checkedBlock10 ⟨offset, ho⟩
  · exact checkedBlock11 ⟨offset, ho⟩
  · exact checkedBlock12 ⟨offset, ho⟩
  · exact checkedBlock13 ⟨offset, ho⟩
  · exact checkedBlock14 ⟨offset, ho⟩
  · exact checkedBlock15 ⟨offset, ho⟩
  · change 512 + offset < 528 at h
    exact checkedBlock16 ⟨offset, by omega⟩

theorem leftChecked (i : LeftIndex) : ∃ row, checkLeft i = true ∧ checkRow i row = true := by
  let block : Fin 17 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let offset := i.val % 32
  have he : 32 * block.val + offset = i.val := Nat.div_add_mod _ _
  have ho : offset < 32 := Nat.mod_lt _ (by decide)
  have hb : 32 * block.val + offset < 528 := he.symm ▸ i.isLt
  have hi : (⟨32 * block.val + offset, hb⟩ : LeftIndex) = i := Fin.ext he
  exact hi ▸ checkedBlock block offset ho hb

end Rubik.Cube.Odd.HTM.DiameterOrbit
