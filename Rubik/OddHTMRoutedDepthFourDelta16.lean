module

public import Rubik.OddHTMRoutedDepthFourDelta16Part0
public import Rubik.OddHTMRoutedDepthFourDelta16Part1
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase17Delta16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAdded16 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 4391 (chooseLaneBatch 1190 (savedLaneLayer (depthFourDeltaRows16_0.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows16_1.map Prod.fst))) (chooseLaneBatch 16440 (savedLaneLayer (depthFourDeltaRows16_2.map Prod.fst)) (chooseLaneBatch 39268 (savedLaneLayer (depthFourDeltaRows16_3.map Prod.fst)) (savedLaneLayer (depthFourDeltaRows16_4.map Prod.fst)))))

theorem depthFourAdded16_sound : ∀ c, RowSound 16 c (packSavedLanes (depthFourAdded16 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound depthFourDeltaRows16_0_sound depthFourDeltaRows16_1_sound) (chooseLaneBatch_sound depthFourDeltaRows16_2_sound (chooseLaneBatch_sound depthFourDeltaRows16_3_sound depthFourDeltaRows16_4_sound)))

noncomputable def depthFourLayer16 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase17Layer16 c) (depthFourAdded16 c)

theorem depthFourLayer16_sound (c : Fin 40320) : RowSound 16 c (packSavedLanes (depthFourLayer16 c)) :=
  (phase17Layer16_sound c).merge_lanes (depthFourAdded16_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
