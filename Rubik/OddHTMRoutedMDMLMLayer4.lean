module

public import Rubik.OddHTMRoutedMDMLMLayer4Part0
public import Rubik.OddHTMRoutedMDMLMLayer4Part1
public import Rubik.OddHTMRoutedMDMLMLayer4Part2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer4 : Fin 40320 → RawMixedRow :=
  (chooseRawMixedBatch 3094 (savedRawMixedLayer mdmlmPhaseRows4_0) (chooseRawMixedBatch 13708 (savedRawMixedLayer mdmlmPhaseRows4_1) (savedRawMixedLayer mdmlmPhaseRows4_2)))

theorem mdmlmPhaseLayer4_sound : ∀ c, (mdmlmPhaseLayer4 c).Sound 4 c :=
  (chooseRawMixedBatch_sound mdmlmPhaseRows4_0_sound (chooseRawMixedBatch_sound mdmlmPhaseRows4_1_sound mdmlmPhaseRows4_2_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
