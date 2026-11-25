module

public import Rubik.OddHTMRoutedDepthFourAHAGDelta5Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourADMADelta5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourAHAGAdded5 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (depthFourAHAGDeltaRows5_0.map Prod.fst))

theorem depthFourAHAGAdded5_sound : ∀ c, RowSound 5 c (packSavedLanes (depthFourAHAGAdded5 c)) :=
  depthFourAHAGDeltaRows5_0_sound

noncomputable def depthFourAHAGLayer5 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourADMALayer5 c) (depthFourAHAGAdded5 c)

theorem depthFourAHAGLayer5_sound (c : Fin 40320) : RowSound 5 c (packSavedLanes (depthFourAHAGLayer5 c)) :=
  (depthFourADMALayer5_sound c).merge_lanes (depthFourAHAGAdded5_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
