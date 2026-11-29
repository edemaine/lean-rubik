module

public import Rubik.OddHTMRoutedPhase17Delta15Part0
public import Rubik.OddHTMRoutedPhase17Delta15Part1
public import Rubik.OddHTMRoutedPhase17Delta15Part2
public import Rubik.OddHTMRoutedPhase17Delta15Part3
public import Rubik.OddHTMRoutedPhase17Delta15Part4
public import Rubik.OddHTMRoutedPhase17Delta15Part5
public import Rubik.OddHTMRoutedPhase17Delta15Part6
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added15 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 8541 (chooseLaneBatch 3374 (chooseLaneBatch 1307 (chooseLaneBatch 304 (savedLaneLayer (phase17DeltaRows15_0.map Prod.fst)) (chooseLaneBatch 848 (savedLaneLayer (phase17DeltaRows15_1.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_2.map Prod.fst)))) (chooseLaneBatch 1929 (savedLaneLayer (phase17DeltaRows15_3.map Prod.fst)) (chooseLaneBatch 2537 (savedLaneLayer (phase17DeltaRows15_4.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_5.map Prod.fst))))) (chooseLaneBatch 5176 (chooseLaneBatch 4039 (savedLaneLayer (phase17DeltaRows15_6.map Prod.fst)) (chooseLaneBatch 4628 (savedLaneLayer (phase17DeltaRows15_7.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_8.map Prod.fst)))) (chooseLaneBatch 6471 (chooseLaneBatch 5709 (savedLaneLayer (phase17DeltaRows15_9.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_10.map Prod.fst))) (chooseLaneBatch 7396 (savedLaneLayer (phase17DeltaRows15_11.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_12.map Prod.fst)))))) (chooseLaneBatch 19247 (chooseLaneBatch 11915 (chooseLaneBatch 9405 (savedLaneLayer (phase17DeltaRows15_13.map Prod.fst)) (chooseLaneBatch 10725 (savedLaneLayer (phase17DeltaRows15_14.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_15.map Prod.fst)))) (chooseLaneBatch 15790 (chooseLaneBatch 14218 (savedLaneLayer (phase17DeltaRows15_16.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_17.map Prod.fst))) (chooseLaneBatch 16991 (savedLaneLayer (phase17DeltaRows15_18.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_19.map Prod.fst))))) (chooseLaneBatch 27915 (chooseLaneBatch 22156 (savedLaneLayer (phase17DeltaRows15_20.map Prod.fst)) (chooseLaneBatch 25325 (savedLaneLayer (phase17DeltaRows15_21.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_22.map Prod.fst)))) (chooseLaneBatch 35236 (chooseLaneBatch 31936 (savedLaneLayer (phase17DeltaRows15_23.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_24.map Prod.fst))) (chooseLaneBatch 38351 (savedLaneLayer (phase17DeltaRows15_25.map Prod.fst)) (savedLaneLayer (phase17DeltaRows15_26.map Prod.fst)))))))

theorem phase17Added15_sound : ∀ c, RowSound 15 c (packSavedLanes (phase17Added15 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_0_sound (chooseLaneBatch_sound phase17DeltaRows15_1_sound phase17DeltaRows15_2_sound)) (chooseLaneBatch_sound phase17DeltaRows15_3_sound (chooseLaneBatch_sound phase17DeltaRows15_4_sound phase17DeltaRows15_5_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_6_sound (chooseLaneBatch_sound phase17DeltaRows15_7_sound phase17DeltaRows15_8_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_9_sound phase17DeltaRows15_10_sound) (chooseLaneBatch_sound phase17DeltaRows15_11_sound phase17DeltaRows15_12_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_13_sound (chooseLaneBatch_sound phase17DeltaRows15_14_sound phase17DeltaRows15_15_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_16_sound phase17DeltaRows15_17_sound) (chooseLaneBatch_sound phase17DeltaRows15_18_sound phase17DeltaRows15_19_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_20_sound (chooseLaneBatch_sound phase17DeltaRows15_21_sound phase17DeltaRows15_22_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows15_23_sound phase17DeltaRows15_24_sound) (chooseLaneBatch_sound phase17DeltaRows15_25_sound phase17DeltaRows15_26_sound)))))

noncomputable def phase17Layer15 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer15 c) (phase17Added15 c)

theorem phase17Layer15_sound (c : Fin 40320) : RowSound 15 c (packSavedLanes (phase17Layer15 c)) :=
  (phase18Layer15_sound c).merge_lanes (phase17Added15_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
