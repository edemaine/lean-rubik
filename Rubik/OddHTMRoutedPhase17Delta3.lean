module

public import Rubik.OddHTMRoutedPhase17Delta3Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added3 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (phase17DeltaRows3_0.map Prod.fst))

theorem phase17Added3_sound : ∀ c, RowSound 3 c (packSavedLanes (phase17Added3 c)) :=
  phase17DeltaRows3_0_sound

noncomputable def phase17Layer3 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer3 c) (phase17Added3 c)

theorem phase17Layer3_sound (c : Fin 40320) : RowSound 3 c (packSavedLanes (phase17Layer3 c)) :=
  (phase18Layer3_sound c).merge_lanes (phase17Added3_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
