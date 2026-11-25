module

public import Rubik.OddHTMRoutedPhase17Delta5Part0
public import Rubik.OddHTMRoutedPhase17Delta5Part1
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added5 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 17346 (chooseLaneBatch 5297 (savedLaneLayer (phase17DeltaRows5_0.map Prod.fst)) (chooseLaneBatch 13573 (savedLaneLayer (phase17DeltaRows5_1.map Prod.fst)) (savedLaneLayer (phase17DeltaRows5_2.map Prod.fst)))) (chooseLaneBatch 28816 (chooseLaneBatch 23132 (savedLaneLayer (phase17DeltaRows5_3.map Prod.fst)) (savedLaneLayer (phase17DeltaRows5_4.map Prod.fst))) (chooseLaneBatch 34571 (savedLaneLayer (phase17DeltaRows5_5.map Prod.fst)) (savedLaneLayer (phase17DeltaRows5_6.map Prod.fst)))))

theorem phase17Added5_sound : ∀ c, RowSound 5 c (packSavedLanes (phase17Added5 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows5_0_sound (chooseLaneBatch_sound phase17DeltaRows5_1_sound phase17DeltaRows5_2_sound)) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows5_3_sound phase17DeltaRows5_4_sound) (chooseLaneBatch_sound phase17DeltaRows5_5_sound phase17DeltaRows5_6_sound)))

noncomputable def phase17Layer5 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer5 c) (phase17Added5 c)

theorem phase17Layer5_sound (c : Fin 40320) : RowSound 5 c (packSavedLanes (phase17Layer5 c)) :=
  (phase18Layer5_sound c).merge_lanes (phase17Added5_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
