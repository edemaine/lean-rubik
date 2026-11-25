module

public import Rubik.OddHTMRoutedMDMLMLayer8Complete
public import Rubik.OddHTMRoutedMDMLMLayer10Prior8Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer8ForCover (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer8Complete c).union ((savedRawMixedLayer mdmlmForCoverRows8_0) c)

theorem mdmlmPhaseLayer8ForCover_sound (c : Fin 40320) :
    (mdmlmPhaseLayer8ForCover c).Sound 8 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer8Complete_sound c) (mdmlmForCoverRows8_0_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
