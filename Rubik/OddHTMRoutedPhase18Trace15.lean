module

public import Rubik.OddHTMRoutedPhase18Trace15Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase18Layer15 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 2255 (savedLaneLayer (phase18Rows15_0.map Prod.fst)) (chooseLaneBatch 15320 (savedLaneLayer (phase18Rows15_1.map Prod.fst)) (savedLaneLayer (phase18Rows15_2.map Prod.fst))))

theorem phase18Layer15_sound : ∀ c, RowSound 15 c (packSavedLanes (phase18Layer15 c)) :=
  (chooseLaneBatch_sound phase18Rows15_0_sound (chooseLaneBatch_sound phase18Rows15_1_sound phase18Rows15_2_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
