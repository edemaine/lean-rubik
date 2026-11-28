module

public import Rubik.OddHTMDiameterEndgamePart0
public import Rubik.OddHTMDiameterEndgamePart1
public import Rubik.OddHTMDiameterEndgamePart2
public import Rubik.OddHTMDiameterEndgamePart3
public import Rubik.OddHTMDiameterEndgamePart4
public import Rubik.OddHTMDiameterEndgamePart5
public import Rubik.OddHTMDiameterEndgamePart6
public import Rubik.OddHTMDiameterEndgamePart7
public import Rubik.OddHTMDiameterEndgamePart8
public import Rubik.OddHTMDiameterEndgamePart9
public import Rubik.OddHTMDiameterEndgamePart10
public import Rubik.OddHTMDiameterEndgamePart11
public import Rubik.OddHTMDiameterEndgamePart12
public import Rubik.OddHTMDiameterEndgamePart13
public import Rubik.OddHTMDiameterEndgamePart14
public import Rubik.OddHTMDiameterEndgamePart15
public import Rubik.OddHTMDiameterEndgamePart16
public import Rubik.OddHTMDiameterEndgamePart17
public import Rubik.OddHTMDiameterEndgamePart18
public import Rubik.OddHTMDiameterEndgamePart19
public import Rubik.OddHTMDiameterEndgamePart20
public import Rubik.OddHTMDiameterEndgamePart21
public import Rubik.OddHTMDiameterEndgamePart22
public import Rubik.OddHTMDiameterEndgamePart23
public import Rubik.OddHTMDiameterEndgamePart24
public import Rubik.OddHTMDiameterEndgamePart25
public import Rubik.OddHTMDiameterEndgamePart26
public import Rubik.OddHTMDiameterEndgamePart27
public import Rubik.OddHTMDiameterEndgamePart28
public import Rubik.OddHTMDiameterEndgamePart29
public import Rubik.OddHTMDiameterEndgamePart30
public import Rubik.OddHTMDiameterEndgamePart31
public import Rubik.OddHTMDiameterEndgamePart32
public import Rubik.OddHTMDiameterEndgamePart33
public import Rubik.OddHTMDiameterEndgamePart34
public import Rubik.OddHTMDiameterEndgamePart35
public import Rubik.OddHTMDiameterEndgamePart36
public import Rubik.OddHTMDiameterEndgamePart37
public import Rubik.OddHTMDiameterEndgamePart38
public import Rubik.OddHTMDiameterEndgamePart39
public import Rubik.OddHTMDiameterEndgamePart40
public import Rubik.OddHTMDiameterEndgamePart41
import Mathlib.Tactic

/-! Collect the checked front entries and symmetry routes. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

private theorem block_checked (batch : Fin 84) (offset : Fin 32)
    (h : 32 * batch.val + offset.val < 2688) :
    ∃ row, checkFront ⟨32 * batch.val + offset.val, h⟩ = true ∧
      checkRow ⟨32 * batch.val + offset.val, h⟩ row = true := by
  fin_cases batch
  · exact endgameBlock0 offset
  · exact endgameBlock1 offset
  · exact endgameBlock2 offset
  · exact endgameBlock3 offset
  · exact endgameBlock4 offset
  · exact endgameBlock5 offset
  · exact endgameBlock6 offset
  · exact endgameBlock7 offset
  · exact endgameBlock8 offset
  · exact endgameBlock9 offset
  · exact endgameBlock10 offset
  · exact endgameBlock11 offset
  · exact endgameBlock12 offset
  · exact endgameBlock13 offset
  · exact endgameBlock14 offset
  · exact endgameBlock15 offset
  · exact endgameBlock16 offset
  · exact endgameBlock17 offset
  · exact endgameBlock18 offset
  · exact endgameBlock19 offset
  · exact endgameBlock20 offset
  · exact endgameBlock21 offset
  · exact endgameBlock22 offset
  · exact endgameBlock23 offset
  · exact endgameBlock24 offset
  · exact endgameBlock25 offset
  · exact endgameBlock26 offset
  · exact endgameBlock27 offset
  · exact endgameBlock28 offset
  · exact endgameBlock29 offset
  · exact endgameBlock30 offset
  · exact endgameBlock31 offset
  · exact endgameBlock32 offset
  · exact endgameBlock33 offset
  · exact endgameBlock34 offset
  · exact endgameBlock35 offset
  · exact endgameBlock36 offset
  · exact endgameBlock37 offset
  · exact endgameBlock38 offset
  · exact endgameBlock39 offset
  · exact endgameBlock40 offset
  · exact endgameBlock41 offset
  · exact endgameBlock42 offset
  · exact endgameBlock43 offset
  · exact endgameBlock44 offset
  · exact endgameBlock45 offset
  · exact endgameBlock46 offset
  · exact endgameBlock47 offset
  · exact endgameBlock48 offset
  · exact endgameBlock49 offset
  · exact endgameBlock50 offset
  · exact endgameBlock51 offset
  · exact endgameBlock52 offset
  · exact endgameBlock53 offset
  · exact endgameBlock54 offset
  · exact endgameBlock55 offset
  · exact endgameBlock56 offset
  · exact endgameBlock57 offset
  · exact endgameBlock58 offset
  · exact endgameBlock59 offset
  · exact endgameBlock60 offset
  · exact endgameBlock61 offset
  · exact endgameBlock62 offset
  · exact endgameBlock63 offset
  · exact endgameBlock64 offset
  · exact endgameBlock65 offset
  · exact endgameBlock66 offset
  · exact endgameBlock67 offset
  · exact endgameBlock68 offset
  · exact endgameBlock69 offset
  · exact endgameBlock70 offset
  · exact endgameBlock71 offset
  · exact endgameBlock72 offset
  · exact endgameBlock73 offset
  · exact endgameBlock74 offset
  · exact endgameBlock75 offset
  · exact endgameBlock76 offset
  · exact endgameBlock77 offset
  · exact endgameBlock78 offset
  · exact endgameBlock79 offset
  · exact endgameBlock80 offset
  · exact endgameBlock81 offset
  · exact endgameBlock82 offset
  · exact endgameBlock83 offset

theorem frontChecked (i : FrontIndex) : ∃ row, checkFront i = true ∧ checkRow i row = true := by
  let batch : Fin 84 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let offset : Fin 32 := Fin.ofNat 32 i.val
  have he : 32 * batch.val + offset.val = i.val := Nat.div_add_mod _ _
  have hb : 32 * batch.val + offset.val < 2688 := he.symm ▸ i.isLt
  have hi : (⟨32 * batch.val + offset.val, hb⟩ : FrontIndex) = i := Fin.ext he
  exact hi ▸ block_checked batch offset hb

end Rubik.Cube.Odd.HTM.DiameterEndgame
