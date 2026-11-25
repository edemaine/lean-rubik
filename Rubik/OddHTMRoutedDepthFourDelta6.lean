module

public import Rubik.OddHTMRoutedDepthFourDelta6Part0
public import Rubik.OddHTMRoutedDepthFourDelta6Part1
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase17Delta6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAdded6 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 17592 (chooseLaneBatch 6858 (savedLaneLayer (depthFourDeltaRows6_0.map Prod.fst)) (chooseLaneBatch 13330 (savedLaneLayer (depthFourDeltaRows6_1.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows6_2.map Prod.fst)))) (chooseLaneBatch 30071 (chooseLaneBatch 23112 (savedLaneLayer (depthFourDeltaRows6_3.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows6_4.map Prod.fst))) (chooseLaneBatch 36290 (savedLaneLayer (depthFourDeltaRows6_5.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows6_6.map Prod.fst)))))

theorem depthFourAdded6_sound : ∀ c, RowSound 6 c (packSavedLanes (depthFourAdded6 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows6_0_sound (chooseLaneBatch_sound depthFourDeltaRows6_1_sound depthFourDeltaRows6_2_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows6_3_sound depthFourDeltaRows6_4_sound) (chooseLaneBatch_sound depthFourDeltaRows6_5_sound depthFourDeltaRows6_6_sound)))

noncomputable def depthFourLayer6 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase17Layer6 c) (depthFourAdded6 c)

theorem depthFourLayer6_sound (c : Fin 40320) : RowSound 6 c (packSavedLanes (depthFourLayer6 c)) :=
  (phase17Layer6_sound c).merge_lanes (depthFourAdded6_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
