module

public import Rubik.OddHTMRoutedDepthFourADMADelta5Part0
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourDelta5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourADMAAdded5 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (depthFourADMADeltaRows5_0.map Prod.fst))

theorem depthFourADMAAdded5_sound : ∀ c, RowSound 5 c (packSavedLanes (depthFourADMAAdded5 c)) :=
  depthFourADMADeltaRows5_0_sound

noncomputable def depthFourADMALayer5 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourLayer5 c) (depthFourADMAAdded5 c)

theorem depthFourADMALayer5_sound (c : Fin 40320) : RowSound 5 c (packSavedLanes (depthFourADMALayer5 c)) :=
  (depthFourLayer5_sound c).merge_lanes (depthFourADMAAdded5_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
