module

public import Rubik.OddHTMRoutedPhase17Delta4Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added4 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (phase17DeltaRows4_0.map Prod.fst))

theorem phase17Added4_sound : ∀ c, RowSound 4 c (packSavedLanes (phase17Added4 c)) :=
  phase17DeltaRows4_0_sound

noncomputable def phase17Layer4 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer4 c) (phase17Added4 c)

theorem phase17Layer4_sound (c : Fin 40320) : RowSound 4 c (packSavedLanes (phase17Layer4 c)) :=
  (phase18Layer4_sound c).merge_lanes (phase17Added4_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
