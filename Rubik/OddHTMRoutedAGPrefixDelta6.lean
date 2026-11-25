module

public import Rubik.OddHTMRoutedAGPrefixDelta6Part0
public import Rubik.OddHTMRoutedAGPrefixDelta6Part1
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourAHAGDelta6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def agPrefixAdded6 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 22283 (chooseLaneBatch 8309 (savedLaneLayer (agPrefixDeltaRows6_0.map Prod.fst)) (chooseLaneBatch 15283 (savedLaneLayer (agPrefixDeltaRows6_1.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows6_2.map Prod.fst)))) (chooseLaneBatch 30288 (savedLaneLayer (agPrefixDeltaRows6_3.map Prod.fst)) (chooseLaneBatch 36662 (savedLaneLayer (agPrefixDeltaRows6_4.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows6_5.map Prod.fst)))))

theorem agPrefixAdded6_sound : ∀ c, RowSound 6 c (packSavedLanes (agPrefixAdded6 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows6_0_sound (chooseLaneBatch_sound agPrefixDeltaRows6_1_sound agPrefixDeltaRows6_2_sound)) (chooseLaneBatch_sound agPrefixDeltaRows6_3_sound (chooseLaneBatch_sound agPrefixDeltaRows6_4_sound agPrefixDeltaRows6_5_sound)))

noncomputable def agPrefixLayer6 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourAHAGLayer6 c) (agPrefixAdded6 c)

theorem agPrefixLayer6_sound (c : Fin 40320) : RowSound 6 c (packSavedLanes (agPrefixLayer6 c)) :=
  (depthFourAHAGLayer6_sound c).merge_lanes (agPrefixAdded6_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
