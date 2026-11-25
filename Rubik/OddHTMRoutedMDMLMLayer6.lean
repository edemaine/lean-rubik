module

public import Rubik.OddHTMRoutedMDMLMLayer6Part0
public import Rubik.OddHTMRoutedMDMLMLayer6Part1
public import Rubik.OddHTMRoutedMDMLMLayer6Part2
public import Rubik.OddHTMRoutedMDMLMLayer6Part3
public import Rubik.OddHTMRoutedMDMLMLayer6Part4
public import Rubik.OddHTMRoutedMDMLMLayer6Part5
public import Rubik.OddHTMRoutedMDMLMLayer6Part6
public import Rubik.OddHTMRoutedMDMLMLayer6Part7
public import Rubik.OddHTMRoutedMDMLMLayer6Part8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer6 : Fin 40320 → RawMixedRow :=
  (chooseRawMixedBatch 2587 (chooseRawMixedBatch 1167 (chooseRawMixedBatch 747 (savedRawMixedLayer mdmlmPhaseRows6_0) (savedRawMixedLayer mdmlmPhaseRows6_1)) (chooseRawMixedBatch 1487 (savedRawMixedLayer mdmlmPhaseRows6_2) (savedRawMixedLayer mdmlmPhaseRows6_3))) (chooseRawMixedBatch 6401 (chooseRawMixedBatch 5800 (savedRawMixedLayer mdmlmPhaseRows6_4) (savedRawMixedLayer mdmlmPhaseRows6_5)) (chooseRawMixedBatch 7649 (savedRawMixedLayer mdmlmPhaseRows6_6) (chooseRawMixedBatch 12329 (savedRawMixedLayer mdmlmPhaseRows6_7) (savedRawMixedLayer mdmlmPhaseRows6_8)))))

theorem mdmlmPhaseLayer6_sound : ∀ c, (mdmlmPhaseLayer6 c).Sound 6 c :=
  (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows6_0_sound mdmlmPhaseRows6_1_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows6_2_sound mdmlmPhaseRows6_3_sound)) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows6_4_sound mdmlmPhaseRows6_5_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows6_6_sound (chooseRawMixedBatch_sound mdmlmPhaseRows6_7_sound mdmlmPhaseRows6_8_sound))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
