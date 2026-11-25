module

public import Rubik.OddHTMRoutedMDMLMLayer8
public import Rubik.OddHTMRoutedPhaseRawUnion
public import Rubik.OddHTMRoutedMDMLMLayer8ExtendedPart0
public import Rubik.OddHTMRoutedMDMLMLayer8ExtendedPart1
public import Rubik.OddHTMRoutedMDMLMLayer8ExtendedPart2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer8Extended (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer8 c).union ((chooseRawMixedBatch 3507 (savedRawMixedLayer mdmlmPhaseSupplement8_0) (chooseRawMixedBatch 7907 (savedRawMixedLayer mdmlmPhaseSupplement8_1) (savedRawMixedLayer mdmlmPhaseSupplement8_2))) c)

theorem mdmlmPhaseLayer8Extended_sound (c : Fin 40320) : (mdmlmPhaseLayer8Extended c).Sound 8 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer8_sound c) ((chooseRawMixedBatch_sound mdmlmPhaseSupplement8_0_sound (chooseRawMixedBatch_sound mdmlmPhaseSupplement8_1_sound mdmlmPhaseSupplement8_2_sound)) c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
