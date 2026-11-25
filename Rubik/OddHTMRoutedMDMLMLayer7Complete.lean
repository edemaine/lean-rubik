module

public import Rubik.OddHTMRoutedMDMLMLayer7Extended
public import Rubik.OddHTMRoutedPhaseRawUnion
public import Rubik.OddHTMRoutedMDMLMLayer7CompletePart0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer7Complete (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer7Extended c).union ((savedRawMixedLayer mdmlmPhaseCompleteSupplement7_0) c)

theorem mdmlmPhaseLayer7Complete_sound (c : Fin 40320) : (mdmlmPhaseLayer7Complete c).Sound 7 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer7Extended_sound c) (mdmlmPhaseCompleteSupplement7_0_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
