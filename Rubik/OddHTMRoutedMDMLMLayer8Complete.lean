module

public import Rubik.OddHTMRoutedMDMLMLayer8Extended
public import Rubik.OddHTMRoutedPhaseRawUnion
public import Rubik.OddHTMRoutedMDMLMLayer8CompletePart0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer8Complete (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer8Extended c).union ((savedRawMixedLayer mdmlmPhaseCompleteSupplement8_0) c)

theorem mdmlmPhaseLayer8Complete_sound (c : Fin 40320) : (mdmlmPhaseLayer8Complete c).Sound 8 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer8Extended_sound c) (mdmlmPhaseCompleteSupplement8_0_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
