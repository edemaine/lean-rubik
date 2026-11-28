module

public import Rubik.OddHTMDiameterOrbitTwelveCore
import Rubik.OddHTMDiameterOrbitTwelvePart0
import Rubik.OddHTMDiameterOrbitTwelvePart1
import Rubik.OddHTMDiameterOrbitTwelvePart2
import Rubik.OddHTMDiameterOrbitTwelvePart3
import Rubik.OddHTMDiameterOrbitTwelvePart4
import Rubik.OddHTMDiameterOrbitTwelvePart5
import Rubik.OddHTMDiameterOrbitTwelvePart6
import Rubik.OddHTMDiameterOrbitTwelvePart7
import Rubik.OddHTMDiameterOrbitTwelvePart8
import Rubik.OddHTMDiameterOrbitTwelvePart9
import Rubik.OddHTMDiameterOrbitTwelvePart10
import Rubik.OddHTMDiameterOrbitTwelvePart11
import Rubik.OddHTMDiameterOrbitTwelvePart12
import Rubik.OddHTMDiameterOrbitTwelvePart13
import Rubik.OddHTMDiameterOrbitTwelvePart14
import Rubik.OddHTMDiameterOrbitTwelvePart15
import Rubik.OddHTMDiameterOrbitTwelvePart16
import Rubik.OddHTMDiameterOrbitTwelvePart17
import Rubik.OddHTMDiameterOrbitTwelvePart18
import Rubik.OddHTMDiameterOrbitTwelvePart19
import Rubik.OddHTMDiameterOrbitTwelvePart20
import Rubik.OddHTMDiameterOrbitTwelvePart21
import Mathlib.Tactic

/-! Assemble the checked twelve-turn projection routes. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Twelve

private theorem batchChecked (batch : Fin 22) (i : Fin 24) :
    ∃ row, checkRow (⟨24 * batch.val + i.val, by have := batch.isLt; have := i.isLt; omega⟩ :
      LeftIndex) row = true := by
  fin_cases batch
  · exact batch0 i
  · exact batch1 i
  · exact batch2 i
  · exact batch3 i
  · exact batch4 i
  · exact batch5 i
  · exact batch6 i
  · exact batch7 i
  · exact batch8 i
  · exact batch9 i
  · exact batch10 i
  · exact batch11 i
  · exact batch12 i
  · exact batch13 i
  · exact batch14 i
  · exact batch15 i
  · exact batch16 i
  · exact batch17 i
  · exact batch18 i
  · exact batch19 i
  · exact batch20 i
  · exact batch21 i

theorem rowChecked (i : LeftIndex) : ∃ row, checkRow i row = true := by
  let batch : Fin 22 := ⟨i.val / 24, by have := i.isLt; omega⟩
  let offset := Fin.ofNat 24 i.val
  have hi : 24 * batch.val + offset.val = i.val := Nat.div_add_mod _ _
  have hlt : 24 * batch.val + offset.val < 528 := hi.symm ▸ i.isLt
  have hindex : (⟨24 * batch.val + offset.val, hlt⟩ : LeftIndex) = i := Fin.ext hi
  exact hindex ▸ batchChecked batch offset

end Rubik.Cube.Odd.HTM.DiameterOrbit.Twelve
