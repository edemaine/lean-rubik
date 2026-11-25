module

public import Rubik.OddHTMRoutedMDMLMLayer2Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer2 : Fin 40320 → RawMixedRow :=
  (savedRawMixedLayer mdmlmPhaseRows2_0)

theorem mdmlmPhaseLayer2_sound : ∀ c, (mdmlmPhaseLayer2 c).Sound 2 c :=
  mdmlmPhaseRows2_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
