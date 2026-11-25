module

public import Rubik.OddHTMRoutedDepthFourDelta5Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase17Delta5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAdded5 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (depthFourDeltaRows5_0.map Prod.fst))

theorem depthFourAdded5_sound : ∀ c, RowSound 5 c (packSavedLanes (depthFourAdded5 c)) :=
  depthFourDeltaRows5_0_sound

noncomputable def depthFourLayer5 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase17Layer5 c) (depthFourAdded5 c)

theorem depthFourLayer5_sound (c : Fin 40320) : RowSound 5 c (packSavedLanes (depthFourLayer5 c)) :=
  (phase17Layer5_sound c).merge_lanes (depthFourAdded5_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
