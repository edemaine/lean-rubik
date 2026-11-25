module

public import Rubik.OddHTMRoutedPhase18Trace4Part0
public import Rubik.OddHTMRoutedPhase18Trace4Part1
public import Rubik.OddHTMRoutedPhase18Trace4Part2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase18Layer4 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 19662 (chooseLaneBatch 9982 (chooseLaneBatch 5133 (savedLaneLayer phase18Rows4_0) (savedLaneLayer phase18Rows4_1)) (chooseLaneBatch 14754 (savedLaneLayer phase18Rows4_2) (savedLaneLayer phase18Rows4_3))) (chooseLaneBatch 29065 (chooseLaneBatch 24290 (savedLaneLayer phase18Rows4_4) (savedLaneLayer phase18Rows4_5)) (chooseLaneBatch 34575 (savedLaneLayer phase18Rows4_6) (chooseLaneBatch 38928 (savedLaneLayer phase18Rows4_7) (savedLaneLayer phase18Rows4_8)))))

theorem phase18Layer4_sound : ∀ c, RowSound 4 c (packSavedLanes (phase18Layer4 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows4_0_sound phase18Rows4_1_sound) (chooseLaneBatch_sound phase18Rows4_2_sound phase18Rows4_3_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows4_4_sound phase18Rows4_5_sound) (chooseLaneBatch_sound phase18Rows4_6_sound (chooseLaneBatch_sound phase18Rows4_7_sound phase18Rows4_8_sound))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
