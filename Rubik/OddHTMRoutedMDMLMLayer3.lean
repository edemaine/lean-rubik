module

public import Rubik.OddHTMRoutedMDMLMLayer3Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer3 : Fin 40320 → RawMixedRow :=
  (savedRawMixedLayer mdmlmPhaseRows3_0)

theorem mdmlmPhaseLayer3_sound : ∀ c, (mdmlmPhaseLayer3 c).Sound 3 c :=
  mdmlmPhaseRows3_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
