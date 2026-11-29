module

public import Rubik.OddHTMRoutedDepthFourDelta15Part0
public import Rubik.OddHTMRoutedDepthFourDelta15Part1
public import Rubik.OddHTMRoutedDepthFourDelta15Part2
public import Rubik.OddHTMRoutedDepthFourDelta15Part3
public import Rubik.OddHTMRoutedDepthFourDelta15Part4
public import Rubik.OddHTMRoutedDepthFourDelta15Part5
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase17Delta15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAdded15 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 11991 (chooseLaneBatch 2418 (chooseLaneBatch 566 (chooseLaneBatch 235 (savedLaneLayer (depthFourDeltaRows15_0.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_1.map Prod.fst))) (chooseLaneBatch 1166 (savedLaneLayer (depthFourDeltaRows15_2.map Prod.fst)) (chooseLaneBatch 1831 (savedLaneLayer (depthFourDeltaRows15_3.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_4.map Prod.fst))))) (chooseLaneBatch 5638 (chooseLaneBatch 3770 (savedLaneLayer (depthFourDeltaRows15_5.map Prod.fst)) (chooseLaneBatch 4735 (savedLaneLayer (depthFourDeltaRows15_6.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_7.map Prod.fst)))) (chooseLaneBatch 7939 (savedLaneLayer (depthFourDeltaRows15_8.map Prod.fst)) (chooseLaneBatch 9153 (savedLaneLayer (depthFourDeltaRows15_9.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_10.map Prod.fst)))))) (chooseLaneBatch 23985 (chooseLaneBatch 19831 (chooseLaneBatch 15590 (savedLaneLayer (depthFourDeltaRows15_11.map Prod.fst)) (chooseLaneBatch 16680 (savedLaneLayer (depthFourDeltaRows15_12.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_13.map Prod.fst)))) (chooseLaneBatch 21484 (savedLaneLayer (depthFourDeltaRows15_14.map Prod.fst)) (chooseLaneBatch 22833 (savedLaneLayer (depthFourDeltaRows15_15.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_16.map Prod.fst))))) (chooseLaneBatch 30503 (chooseLaneBatch 25433 (savedLaneLayer (depthFourDeltaRows15_17.map Prod.fst)) (chooseLaneBatch 27586 (savedLaneLayer (depthFourDeltaRows15_18.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_19.map Prod.fst)))) (chooseLaneBatch 34866 (savedLaneLayer (depthFourDeltaRows15_20.map Prod.fst)) (chooseLaneBatch 39266 (savedLaneLayer (depthFourDeltaRows15_21.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows15_22.map Prod.fst)))))))

theorem depthFourAdded15_sound : ∀ c, RowSound 15 c (packSavedLanes (depthFourAdded15 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows15_0_sound depthFourDeltaRows15_1_sound) (chooseLaneBatch_sound depthFourDeltaRows15_2_sound (chooseLaneBatch_sound depthFourDeltaRows15_3_sound depthFourDeltaRows15_4_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows15_5_sound (chooseLaneBatch_sound depthFourDeltaRows15_6_sound depthFourDeltaRows15_7_sound)) (chooseLaneBatch_sound depthFourDeltaRows15_8_sound (chooseLaneBatch_sound depthFourDeltaRows15_9_sound depthFourDeltaRows15_10_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows15_11_sound (chooseLaneBatch_sound depthFourDeltaRows15_12_sound depthFourDeltaRows15_13_sound)) (chooseLaneBatch_sound depthFourDeltaRows15_14_sound (chooseLaneBatch_sound depthFourDeltaRows15_15_sound depthFourDeltaRows15_16_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows15_17_sound (chooseLaneBatch_sound depthFourDeltaRows15_18_sound depthFourDeltaRows15_19_sound)) (chooseLaneBatch_sound depthFourDeltaRows15_20_sound (chooseLaneBatch_sound depthFourDeltaRows15_21_sound depthFourDeltaRows15_22_sound)))))

noncomputable def depthFourLayer15 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase17Layer15 c) (depthFourAdded15 c)

theorem depthFourLayer15_sound (c : Fin 40320) : RowSound 15 c (packSavedLanes (depthFourLayer15 c)) :=
  (phase17Layer15_sound c).merge_lanes (depthFourAdded15_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
