module

public import Rubik.OddHTMRoutedPhase17Delta17Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added17 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 15932 (savedLaneLayer (phase17DeltaRows17_0.map Prod.fst)) (savedLaneLayer (phase17DeltaRows17_1.map Prod.fst)))

theorem phase17Added17_sound : ∀ c, RowSound 17 c (packSavedLanes (phase17Added17 c)) :=
  (chooseLaneBatch_sound phase17DeltaRows17_0_sound phase17DeltaRows17_1_sound)

noncomputable def phase17Layer17 := phase17Added17

theorem phase17Layer17_sound := phase17Added17_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
