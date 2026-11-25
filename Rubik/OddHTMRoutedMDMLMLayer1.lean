module

public import Rubik.OddHTMRoutedMDMLMLayer1Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer1 : Fin 40320 → RawMixedRow :=
  (savedRawMixedLayer mdmlmPhaseRows1_0)

theorem mdmlmPhaseLayer1_sound : ∀ c, (mdmlmPhaseLayer1 c).Sound 1 c :=
  mdmlmPhaseRows1_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
