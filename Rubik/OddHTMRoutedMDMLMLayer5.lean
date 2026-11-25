module

public import Rubik.OddHTMRoutedMDMLMLayer5Part0
public import Rubik.OddHTMRoutedMDMLMLayer5Part1
public import Rubik.OddHTMRoutedMDMLMLayer5Part2
public import Rubik.OddHTMRoutedMDMLMLayer5Part3
public import Rubik.OddHTMRoutedMDMLMLayer5Part4
public import Rubik.OddHTMRoutedMDMLMLayer5Part5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer5 : Fin 40320 → RawMixedRow :=
  (chooseRawMixedBatch 6117 (chooseRawMixedBatch 1111 (savedRawMixedLayer mdmlmPhaseRows5_0) (chooseRawMixedBatch 2252 (savedRawMixedLayer mdmlmPhaseRows5_1) (savedRawMixedLayer mdmlmPhaseRows5_2))) (chooseRawMixedBatch 8143 (savedRawMixedLayer mdmlmPhaseRows5_3) (chooseRawMixedBatch 20108 (savedRawMixedLayer mdmlmPhaseRows5_4) (savedRawMixedLayer mdmlmPhaseRows5_5))))

theorem mdmlmPhaseLayer5_sound : ∀ c, (mdmlmPhaseLayer5 c).Sound 5 c :=
  (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows5_0_sound (chooseRawMixedBatch_sound mdmlmPhaseRows5_1_sound mdmlmPhaseRows5_2_sound)) (chooseRawMixedBatch_sound mdmlmPhaseRows5_3_sound (chooseRawMixedBatch_sound mdmlmPhaseRows5_4_sound mdmlmPhaseRows5_5_sound)))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
