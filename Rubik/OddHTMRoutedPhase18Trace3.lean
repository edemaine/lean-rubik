module

public import Rubik.OddHTMRoutedPhase18Trace3Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase18Layer3 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 16148 (savedLaneLayer phase18Rows3_0) (chooseLaneBatch 31518 (savedLaneLayer phase18Rows3_1) (savedLaneLayer phase18Rows3_2)))

theorem phase18Layer3_sound : ∀ c, RowSound 3 c (packSavedLanes (phase18Layer3 c)) :=
  (chooseLaneBatch_sound phase18Rows3_0_sound (chooseLaneBatch_sound phase18Rows3_1_sound phase18Rows3_2_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
