module

public import Rubik.OddHTMRoutedAGPrefixDelta5Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourAHAGDelta5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def agPrefixAdded5 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (agPrefixDeltaRows5_0.map Prod.fst))

theorem agPrefixAdded5_sound : ∀ c, RowSound 5 c (packSavedLanes (agPrefixAdded5 c)) :=
  agPrefixDeltaRows5_0_sound

noncomputable def agPrefixLayer5 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourAHAGLayer5 c) (agPrefixAdded5 c)

theorem agPrefixLayer5_sound (c : Fin 40320) : RowSound 5 c (packSavedLanes (agPrefixLayer5 c)) :=
  (depthFourAHAGLayer5_sound c).merge_lanes (agPrefixAdded5_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
