module

public import Rubik.OddHTMRoutedPhase17Delta16Part0
public import Rubik.OddHTMRoutedPhase17Delta16Part1
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added16 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 5072 (chooseLaneBatch 1390 (savedLaneLayer (phase17DeltaRows16_0.map Prod.fst)) (savedLaneLayer (phase17DeltaRows16_1.map Prod.fst))) (chooseLaneBatch 6948 (savedLaneLayer (phase17DeltaRows16_2.map Prod.fst)) (chooseLaneBatch 12461 (savedLaneLayer (phase17DeltaRows16_3.map Prod.fst)) (savedLaneLayer (phase17DeltaRows16_4.map Prod.fst)))))

theorem phase17Added16_sound : ∀ c, RowSound 16 c (packSavedLanes (phase17Added16 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows16_0_sound phase17DeltaRows16_1_sound) (chooseLaneBatch_sound phase17DeltaRows16_2_sound (chooseLaneBatch_sound phase17DeltaRows16_3_sound phase17DeltaRows16_4_sound)))

noncomputable def phase17Layer16 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer16 c) (phase17Added16 c)

theorem phase17Layer16_sound (c : Fin 40320) : RowSound 16 c (packSavedLanes (phase17Layer16 c)) :=
  (phase18Layer16_sound c).merge_lanes (phase17Added16_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
