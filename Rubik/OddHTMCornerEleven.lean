module

public import Rubik.OddHTMCornerElevenSound
import Rubik.OddHTMCornerElevenPart0
import Rubik.OddHTMCornerElevenPart1
import Rubik.OddHTMCornerElevenPart2
import Rubik.OddHTMCornerElevenPart3
import Rubik.OddHTMCornerElevenPart4
import Rubik.OddHTMCornerElevenPart5
import Rubik.OddHTMCornerElevenPart6
import Rubik.OddHTMCornerElevenPart7
import Rubik.OddHTMCornerElevenPart8
import Rubik.OddHTMCornerElevenPart9
import Rubik.OddHTMCornerElevenPart10
import Rubik.OddHTMCornerElevenPart11
import Rubik.OddHTMCornerElevenPart12
import Rubik.OddHTMCornerElevenPart13
import Rubik.OddHTMCornerElevenPart14
import Rubik.OddHTMCornerElevenPart15
import Rubik.OddHTMCornerElevenPart16
import Rubik.OddHTMCornerElevenPart17
import Rubik.OddHTMCornerElevenPart18
import Rubik.OddHTMCornerElevenPart19
import Rubik.OddHTMCornerElevenPart20
import Rubik.OddHTMCornerElevenPart21
import Rubik.OddHTMCornerElevenPart22
import Rubik.OddHTMCornerElevenPart23
import Mathlib.Tactic

/-! Assemble the verified coverage for every reference marker. -/

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Eleven

private noncomputable def plans (i : Fin 24) : Plan :=
  (#v[plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7, plan8, plan9, plan10, plan11, plan12, plan13, plan14, plan15, plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23] : Vector Plan 24)[i.val]

private theorem geometry (i : Fin 24) : checkPlan i (plans i) = true := by
  fin_cases i
  · exact planChecked0
  · exact planChecked1
  · exact planChecked2
  · exact planChecked3
  · exact planChecked4
  · exact planChecked5
  · exact planChecked6
  · exact planChecked7
  · exact planChecked8
  · exact planChecked9
  · exact planChecked10
  · exact planChecked11
  · exact planChecked12
  · exact planChecked13
  · exact planChecked14
  · exact planChecked15
  · exact planChecked16
  · exact planChecked17
  · exact planChecked18
  · exact planChecked19
  · exact planChecked20
  · exact planChecked21
  · exact planChecked22
  · exact planChecked23

private theorem coverage (i : Fin 24) (b : Fin 70) : checkBlock (plans i) b = true := by
  fin_cases i
  · exact blockChecked0 b
  · exact blockChecked1 b
  · exact blockChecked2 b
  · exact blockChecked3 b
  · exact blockChecked4 b
  · exact blockChecked5 b
  · exact blockChecked6 b
  · exact blockChecked7 b
  · exact blockChecked8 b
  · exact blockChecked9 b
  · exact blockChecked10 b
  · exact blockChecked11 b
  · exact blockChecked12 b
  · exact blockChecked13 b
  · exact blockChecked14 b
  · exact blockChecked15 b
  · exact blockChecked16 b
  · exact blockChecked17 b
  · exact blockChecked18 b
  · exact blockChecked19 b
  · exact blockChecked20 b
  · exact blockChecked21 b
  · exact blockChecked22 b
  · exact blockChecked23 b

/-- The corners of every face-turn scramble can be solved in eleven turns. -/
public theorem corner_solve_eleven (w : List Turn) :
    ∃ word : List Turn, word.length ≤ 11 ∧
      ∀ e : CornerSticker, eval action (w ++ word) (cornerSticker e) = cornerSticker e :=
  solve_of_checks plans geometry coverage w

end Rubik.Cube.Odd.HTM.CornerAnchor.Eleven
