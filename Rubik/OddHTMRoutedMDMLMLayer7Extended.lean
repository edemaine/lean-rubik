module

public import Rubik.OddHTMRoutedMDMLMLayer7
public import Rubik.OddHTMRoutedPhaseRawUnion
public import Rubik.OddHTMRoutedMDMLMLayer7ExtendedPart0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer7Extended (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer7 c).union ((savedRawMixedLayer mdmlmPhaseSupplement7_0) c)

theorem mdmlmPhaseLayer7Extended_sound (c : Fin 40320) : (mdmlmPhaseLayer7Extended c).Sound 7 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer7_sound c) (mdmlmPhaseSupplement7_0_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
