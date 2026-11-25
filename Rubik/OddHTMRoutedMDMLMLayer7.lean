module

public import Rubik.OddHTMRoutedMDMLMLayer7Part0
public import Rubik.OddHTMRoutedMDMLMLayer7Part1
public import Rubik.OddHTMRoutedMDMLMLayer7Part2
public import Rubik.OddHTMRoutedMDMLMLayer7Part3
public import Rubik.OddHTMRoutedMDMLMLayer7Part4
public import Rubik.OddHTMRoutedMDMLMLayer7Part5
public import Rubik.OddHTMRoutedMDMLMLayer7Part6
public import Rubik.OddHTMRoutedMDMLMLayer7Part7
public import Rubik.OddHTMRoutedMDMLMLayer7Part8
public import Rubik.OddHTMRoutedMDMLMLayer7Part9
public import Rubik.OddHTMRoutedMDMLMLayer7Part10
public import Rubik.OddHTMRoutedMDMLMLayer7Part11
public import Rubik.OddHTMRoutedMDMLMLayer7Part12
public import Rubik.OddHTMRoutedMDMLMLayer7Part13
public import Rubik.OddHTMRoutedMDMLMLayer7Part14
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer7 : Fin 40320 → RawMixedRow :=
  (chooseRawMixedBatch 2577 (chooseRawMixedBatch 1016 (chooseRawMixedBatch 288 (savedRawMixedLayer mdmlmPhaseRows7_0) (chooseRawMixedBatch 853 (savedRawMixedLayer mdmlmPhaseRows7_1) (savedRawMixedLayer mdmlmPhaseRows7_2))) (chooseRawMixedBatch 1427 (chooseRawMixedBatch 1230 (savedRawMixedLayer mdmlmPhaseRows7_3) (savedRawMixedLayer mdmlmPhaseRows7_4)) (chooseRawMixedBatch 1978 (savedRawMixedLayer mdmlmPhaseRows7_5) (savedRawMixedLayer mdmlmPhaseRows7_6)))) (chooseRawMixedBatch 6944 (chooseRawMixedBatch 5915 (chooseRawMixedBatch 3978 (savedRawMixedLayer mdmlmPhaseRows7_7) (savedRawMixedLayer mdmlmPhaseRows7_8)) (chooseRawMixedBatch 6286 (savedRawMixedLayer mdmlmPhaseRows7_9) (savedRawMixedLayer mdmlmPhaseRows7_10))) (chooseRawMixedBatch 9535 (chooseRawMixedBatch 7751 (savedRawMixedLayer mdmlmPhaseRows7_11) (savedRawMixedLayer mdmlmPhaseRows7_12)) (chooseRawMixedBatch 19244 (savedRawMixedLayer mdmlmPhaseRows7_13) (savedRawMixedLayer mdmlmPhaseRows7_14)))))

theorem mdmlmPhaseLayer7_sound : ∀ c, (mdmlmPhaseLayer7 c).Sound 7 c :=
  (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows7_0_sound (chooseRawMixedBatch_sound mdmlmPhaseRows7_1_sound mdmlmPhaseRows7_2_sound)) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows7_3_sound mdmlmPhaseRows7_4_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows7_5_sound mdmlmPhaseRows7_6_sound))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows7_7_sound mdmlmPhaseRows7_8_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows7_9_sound mdmlmPhaseRows7_10_sound)) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows7_11_sound mdmlmPhaseRows7_12_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows7_13_sound mdmlmPhaseRows7_14_sound))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
