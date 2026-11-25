module

public import Rubik.OddHTMRoutedDepthFourADMADelta6Part0
public import Rubik.OddHTMRoutedDepthFourADMADelta6Part1
public import Rubik.OddHTMRoutedDepthFourADMADelta6Part2
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourDelta6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourADMAAdded6 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 20388 (chooseLaneBatch 8488 (chooseLaneBatch 3892 (savedLaneLayer (depthFourADMADeltaRows6_0.map Prod.fst)) (savedLaneLayer (depthFourADMADeltaRows6_1.map Prod.fst))) (chooseLaneBatch 12716 (savedLaneLayer (depthFourADMADeltaRows6_2.map Prod.fst)) (chooseLaneBatch 16139 (savedLaneLayer (depthFourADMADeltaRows6_3.map Prod.fst)) (savedLaneLayer (depthFourADMADeltaRows6_4.map Prod.fst))))) (chooseLaneBatch 29065 (chooseLaneBatch 24602 (savedLaneLayer (depthFourADMADeltaRows6_5.map Prod.fst)) (savedLaneLayer (depthFourADMADeltaRows6_6.map Prod.fst))) (chooseLaneBatch 32793 (savedLaneLayer (depthFourADMADeltaRows6_7.map Prod.fst)) (chooseLaneBatch 37280 (savedLaneLayer (depthFourADMADeltaRows6_8.map Prod.fst)) (savedLaneLayer (depthFourADMADeltaRows6_9.map Prod.fst))))))

theorem depthFourADMAAdded6_sound : ∀ c, RowSound 6 c (packSavedLanes (depthFourADMAAdded6 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourADMADeltaRows6_0_sound depthFourADMADeltaRows6_1_sound) (chooseLaneBatch_sound depthFourADMADeltaRows6_2_sound (chooseLaneBatch_sound depthFourADMADeltaRows6_3_sound depthFourADMADeltaRows6_4_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourADMADeltaRows6_5_sound depthFourADMADeltaRows6_6_sound) (chooseLaneBatch_sound depthFourADMADeltaRows6_7_sound (chooseLaneBatch_sound depthFourADMADeltaRows6_8_sound depthFourADMADeltaRows6_9_sound))))

noncomputable def depthFourADMALayer6 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourLayer6 c) (depthFourADMAAdded6 c)

theorem depthFourADMALayer6_sound (c : Fin 40320) : RowSound 6 c (packSavedLanes (depthFourADMALayer6 c)) :=
  (depthFourLayer6_sound c).merge_lanes (depthFourADMAAdded6_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
