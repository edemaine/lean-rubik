module

public import Rubik.OddHTMCornerTwelvePart0
public import Rubik.OddHTMCornerTwelvePart1
public import Rubik.OddHTMCornerTwelvePart2
public import Rubik.OddHTMCornerTwelvePart3
public import Rubik.OddHTMCornerTwelvePart4
public import Rubik.OddHTMCornerTwelvePart5
public import Rubik.OddHTMCornerTwelvePart6
import Mathlib.Tactic

/-! Assemble the checked setup choices. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

theorem alternativesChecked (i : Fin 24) (b : Fin 70) : checkAlternatives i b = true := by
  fin_cases i
  · rfl
  · exact alternativesChecked1 b
  · exact alternativesChecked2 b
  · rfl
  · rfl
  · exact alternativesChecked5 b
  · rfl
  · exact alternativesChecked7 b
  · rfl
  · rfl
  · exact alternativesChecked10 b
  · exact alternativesChecked11 b
  · exact alternativesChecked12 b
  · rfl
  · rfl
  · rfl
  · exact alternativesChecked16 b
  · exact alternativesChecked17 b
  · rfl
  · exact alternativesChecked19 b
  · exact alternativesChecked20 b
  · exact alternativesChecked21 b
  · exact alternativesChecked22 b
  · exact alternativesChecked23 b

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
