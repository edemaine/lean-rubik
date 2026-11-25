module

public import Rubik.OddHTMRoutedDepthFourAHAGDelta6Part0
public import Rubik.OddHTMRoutedDepthFourAHAGDelta6Part1
public import Rubik.OddHTMRoutedDepthFourAHAGDelta6Part2
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourADMADelta6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAHAGAdded6 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 19709 (chooseLaneBatch 11456 (chooseLaneBatch 3578 (savedLaneLayer (depthFourAHAGDeltaRows6_0.map Prod.fst)) (chooseLaneBatch 7875 (savedLaneLayer (depthFourAHAGDeltaRows6_1.map Prod.fst)) (savedLaneLayer (depthFourAHAGDeltaRows6_2.map Prod.fst)))) (chooseLaneBatch 14063 (savedLaneLayer (depthFourAHAGDeltaRows6_3.map Prod.fst)) (chooseLaneBatch 16384 (savedLaneLayer (depthFourAHAGDeltaRows6_4.map Prod.fst)) (savedLaneLayer (depthFourAHAGDeltaRows6_5.map Prod.fst))))) (chooseLaneBatch 30308 (chooseLaneBatch 22717 (savedLaneLayer (depthFourAHAGDeltaRows6_6.map Prod.fst)) (chooseLaneBatch 26345 (savedLaneLayer (depthFourAHAGDeltaRows6_7.map Prod.fst)) (savedLaneLayer (depthFourAHAGDeltaRows6_8.map Prod.fst)))) (chooseLaneBatch 34426 (savedLaneLayer (depthFourAHAGDeltaRows6_9.map Prod.fst)) (chooseLaneBatch 37280 (savedLaneLayer (depthFourAHAGDeltaRows6_10.map Prod.fst)) (savedLaneLayer (depthFourAHAGDeltaRows6_11.map Prod.fst))))))

theorem depthFourAHAGAdded6_sound : ∀ c, RowSound 6 c (packSavedLanes (depthFourAHAGAdded6 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_0_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_1_sound depthFourAHAGDeltaRows6_2_sound)) (chooseLaneBatch_sound depthFourAHAGDeltaRows6_3_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_4_sound depthFourAHAGDeltaRows6_5_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_6_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_7_sound depthFourAHAGDeltaRows6_8_sound)) (chooseLaneBatch_sound depthFourAHAGDeltaRows6_9_sound (chooseLaneBatch_sound depthFourAHAGDeltaRows6_10_sound depthFourAHAGDeltaRows6_11_sound))))

noncomputable def depthFourAHAGLayer6 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourADMALayer6 c) (depthFourAHAGAdded6 c)

theorem depthFourAHAGLayer6_sound (c : Fin 40320) : RowSound 6 c (packSavedLanes (depthFourAHAGLayer6 c)) :=
  (depthFourADMALayer6_sound c).merge_lanes (depthFourAHAGAdded6_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
