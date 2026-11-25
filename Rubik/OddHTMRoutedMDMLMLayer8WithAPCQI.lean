module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQIPart0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer8WithAPCQI (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer8ForCover c).union ((savedRawMixedLayer apcqiReplayRows8_0) c)

theorem mdmlmPhaseLayer8WithAPCQI_sound (c : Fin 40320) : (mdmlmPhaseLayer8WithAPCQI c).Sound 8 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer8ForCover_sound c) (apcqiReplayRows8_0_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
