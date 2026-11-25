module

public import Rubik.OddHTMRoutedDepthFourDelta4Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase17Delta4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAdded4 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (depthFourDeltaRows4_0.map Prod.fst))

theorem depthFourAdded4_sound : ∀ c, RowSound 4 c (packSavedLanes (depthFourAdded4 c)) :=
  depthFourDeltaRows4_0_sound

noncomputable def depthFourLayer4 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase17Layer4 c) (depthFourAdded4 c)

theorem depthFourLayer4_sound (c : Fin 40320) : RowSound 4 c (packSavedLanes (depthFourLayer4 c)) :=
  (phase17Layer4_sound c).merge_lanes (depthFourAdded4_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
