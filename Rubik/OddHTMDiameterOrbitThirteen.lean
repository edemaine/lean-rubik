module

public import Rubik.OddHTMDiameterOrbitThirteenCore
import Rubik.OddHTMDiameterOrbitThirteenPart0
import Rubik.OddHTMDiameterOrbitThirteenPart1
import Rubik.OddHTMDiameterOrbitThirteenPart2
import Rubik.OddHTMDiameterOrbitThirteenPart3
import Rubik.OddHTMDiameterOrbitThirteenPart4
import Rubik.OddHTMDiameterOrbitThirteenPart5
import Rubik.OddHTMDiameterOrbitThirteenPart6
import Rubik.OddHTMDiameterOrbitThirteenPart7
import Rubik.OddHTMDiameterOrbitThirteenPart8
import Rubik.OddHTMDiameterOrbitThirteenPart9
import Rubik.OddHTMDiameterOrbitThirteenPart10
import Rubik.OddHTMDiameterOrbitThirteenPart11
import Rubik.OddHTMDiameterOrbitThirteenPart12
import Rubik.OddHTMDiameterOrbitThirteenPart13
import Rubik.OddHTMDiameterOrbitThirteenPart14
import Rubik.OddHTMDiameterOrbitThirteenPart15
import Rubik.OddHTMDiameterOrbitThirteenPart16
import Rubik.OddHTMDiameterOrbitThirteenPart17
import Rubik.OddHTMDiameterOrbitThirteenPart18
import Rubik.OddHTMDiameterOrbitThirteenPart19
import Rubik.OddHTMDiameterOrbitThirteenPart20
import Rubik.OddHTMDiameterOrbitThirteenPart21
import Mathlib.Tactic

/-! Assemble the checked thirteen-turn projection rows and representative words. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Thirteen

private theorem leftBatch (b : Fin 22) (k : Fin 24) :
    ∃ row, checkLeft ⟨24 * b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩ = true ∧
      checkRow ⟨24 * b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩ row = true := by
  fin_cases b
  · exact leftBatch0 k
  · exact leftBatch1 k
  · exact leftBatch2 k
  · exact leftBatch3 k
  · exact leftBatch4 k
  · exact leftBatch5 k
  · exact leftBatch6 k
  · exact leftBatch7 k
  · exact leftBatch8 k
  · exact leftBatch9 k
  · exact leftBatch10 k
  · exact leftBatch11 k
  · exact leftBatch12 k
  · exact leftBatch13 k
  · exact leftBatch14 k
  · exact leftBatch15 k
  · exact leftBatch16 k
  · exact leftBatch17 k
  · exact leftBatch18 k
  · exact leftBatch19 k
  · exact leftBatch20 k
  · exact leftBatch21 k

theorem leftChecked (i : LeftIndex) : ∃ row, checkLeft i = true ∧ checkRow i row = true := by
  let b : Fin 22 := ⟨i.val / 24, by have := i.isLt; omega⟩
  let k := Fin.ofNat 24 i.val
  have he : 24 * b.val + k.val = i.val := Nat.div_add_mod _ _
  have hb : 24 * b.val + k.val < 528 := he.symm ▸ i.isLt
  have hi : (⟨24 * b.val + k.val, hb⟩ : LeftIndex) = i := Fin.ext he
  exact hi ▸ leftBatch b k

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rightChecks : (List.finRange 360).all checkRight = true := by
  decide +kernel

theorem rightChecked (j : RightIndex) : checkRight j = true :=
  List.all_eq_true.mp rightChecks j (List.mem_finRange j)

private theorem representativeBatch (b : Fin 21) (k : Fin 18) :
    checkRepresentativeBlock (18 * b.val + k.val) = true := by
  fin_cases b
  · exact representativeBatch0 k
  · exact representativeBatch1 k
  · exact representativeBatch2 k
  · exact representativeBatch3 k
  · exact representativeBatch4 k
  · exact representativeBatch5 k
  · exact representativeBatch6 k
  · exact representativeBatch7 k
  · exact representativeBatch8 k
  · exact representativeBatch9 k
  · exact representativeBatch10 k
  · exact representativeBatch11 k
  · exact representativeBatch12 k
  · exact representativeBatch13 k
  · exact representativeBatch14 k
  · exact representativeBatch15 k
  · exact representativeBatch16 k
  · exact representativeBatch17 k
  · exact representativeBatch18 k
  · exact representativeBatch19 k
  · exact representativeBatch20 k

private theorem blockChecked (i : Fin representativeCodes.size) :
    checkRepresentativeBlock i.val = true := by
  let b : Fin 21 := ⟨i.val / 18, by have h : i.val < 378 := i.isLt; omega⟩
  let k := Fin.ofNat 18 i.val
  have he : 18 * b.val + k.val = i.val := Nat.div_add_mod _ _
  simpa only [he] using representativeBatch b k

theorem wordChecked (i : RepresentativeIndex) : checkRepresentative i = true :=
  representative_checked blockChecked i

end Rubik.Cube.Odd.HTM.DiameterOrbit.Thirteen
