module

public import Rubik.OddHTMRoutedPhase18Trace14Part0
public import Rubik.OddHTMRoutedPhase18Trace14Part1
public import Rubik.OddHTMRoutedPhase18Trace14Part2
public import Rubik.OddHTMRoutedPhase18Trace14Part3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase18Layer14 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 11900 (chooseLaneBatch 4087 (chooseLaneBatch 1183 (chooseLaneBatch 628 (savedLaneLayer (phase18Rows14_0.map Prod.fst)) (savedLaneLayer (phase18Rows14_1.map Prod.fst))) (chooseLaneBatch 2255 (savedLaneLayer (phase18Rows14_2.map Prod.fst)) (savedLaneLayer (phase18Rows14_3.map Prod.fst)))) (chooseLaneBatch 6092 (chooseLaneBatch 4919 (savedLaneLayer (phase18Rows14_4.map Prod.fst)) (savedLaneLayer (phase18Rows14_5.map Prod.fst))) (chooseLaneBatch 8759 (savedLaneLayer (phase18Rows14_6.map Prod.fst)) (savedLaneLayer (phase18Rows14_7.map Prod.fst))))) (chooseLaneBatch 25648 (chooseLaneBatch 17157 (chooseLaneBatch 15640 (savedLaneLayer (phase18Rows14_8.map Prod.fst)) (savedLaneLayer (phase18Rows14_9.map Prod.fst))) (chooseLaneBatch 21157 (savedLaneLayer (phase18Rows14_10.map Prod.fst)) (savedLaneLayer (phase18Rows14_11.map Prod.fst)))) (chooseLaneBatch 31317 (chooseLaneBatch 27710 (savedLaneLayer (phase18Rows14_12.map Prod.fst)) (savedLaneLayer (phase18Rows14_13.map Prod.fst))) (chooseLaneBatch 36866 (savedLaneLayer (phase18Rows14_14.map Prod.fst)) (savedLaneLayer (phase18Rows14_15.map Prod.fst))))))

theorem phase18Layer14_sound : ∀ c, RowSound 14 c (packSavedLanes (phase18Layer14 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows14_0_sound phase18Rows14_1_sound) (chooseLaneBatch_sound phase18Rows14_2_sound phase18Rows14_3_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows14_4_sound phase18Rows14_5_sound) (chooseLaneBatch_sound phase18Rows14_6_sound phase18Rows14_7_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows14_8_sound phase18Rows14_9_sound) (chooseLaneBatch_sound phase18Rows14_10_sound phase18Rows14_11_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows14_12_sound phase18Rows14_13_sound) (chooseLaneBatch_sound phase18Rows14_14_sound phase18Rows14_15_sound))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
