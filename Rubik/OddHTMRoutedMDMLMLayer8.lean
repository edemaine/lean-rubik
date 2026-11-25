module

public import Rubik.OddHTMRoutedMDMLMLayer8Part0
public import Rubik.OddHTMRoutedMDMLMLayer8Part1
public import Rubik.OddHTMRoutedMDMLMLayer8Part2
public import Rubik.OddHTMRoutedMDMLMLayer8Part3
public import Rubik.OddHTMRoutedMDMLMLayer8Part4
public import Rubik.OddHTMRoutedMDMLMLayer8Part5
public import Rubik.OddHTMRoutedMDMLMLayer8Part6
public import Rubik.OddHTMRoutedMDMLMLayer8Part7
public import Rubik.OddHTMRoutedMDMLMLayer8Part8
public import Rubik.OddHTMRoutedMDMLMLayer8Part9
public import Rubik.OddHTMRoutedMDMLMLayer8Part10
public import Rubik.OddHTMRoutedMDMLMLayer8Part11
public import Rubik.OddHTMRoutedMDMLMLayer8Part12
public import Rubik.OddHTMRoutedMDMLMLayer8Part13
public import Rubik.OddHTMRoutedMDMLMLayer8Part14
public import Rubik.OddHTMRoutedMDMLMLayer8Part15
public import Rubik.OddHTMRoutedMDMLMLayer8Part16
public import Rubik.OddHTMRoutedMDMLMLayer8Part17
public import Rubik.OddHTMRoutedMDMLMLayer8Part18
public import Rubik.OddHTMRoutedMDMLMLayer8Part19
public import Rubik.OddHTMRoutedMDMLMLayer8Part20
public import Rubik.OddHTMRoutedMDMLMLayer8Part21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mdmlmPhaseLayer8 : Fin 40320 → RawMixedRow :=
  (chooseRawMixedBatch 2541 (chooseRawMixedBatch 1050 (chooseRawMixedBatch 386 (chooseRawMixedBatch 157 (savedRawMixedLayer mdmlmPhaseRows8_0) (savedRawMixedLayer mdmlmPhaseRows8_1)) (chooseRawMixedBatch 815 (savedRawMixedLayer mdmlmPhaseRows8_2) (chooseRawMixedBatch 933 (savedRawMixedLayer mdmlmPhaseRows8_3) (savedRawMixedLayer mdmlmPhaseRows8_4)))) (chooseRawMixedBatch 1431 (chooseRawMixedBatch 1191 (savedRawMixedLayer mdmlmPhaseRows8_5) (chooseRawMixedBatch 1341 (savedRawMixedLayer mdmlmPhaseRows8_6) (savedRawMixedLayer mdmlmPhaseRows8_7))) (chooseRawMixedBatch 1859 (savedRawMixedLayer mdmlmPhaseRows8_8) (chooseRawMixedBatch 2073 (savedRawMixedLayer mdmlmPhaseRows8_9) (savedRawMixedLayer mdmlmPhaseRows8_10))))) (chooseRawMixedBatch 6416 (chooseRawMixedBatch 5361 (chooseRawMixedBatch 3389 (savedRawMixedLayer mdmlmPhaseRows8_11) (savedRawMixedLayer mdmlmPhaseRows8_12)) (chooseRawMixedBatch 5872 (savedRawMixedLayer mdmlmPhaseRows8_13) (chooseRawMixedBatch 6164 (savedRawMixedLayer mdmlmPhaseRows8_14) (savedRawMixedLayer mdmlmPhaseRows8_15)))) (chooseRawMixedBatch 8156 (chooseRawMixedBatch 6944 (savedRawMixedLayer mdmlmPhaseRows8_16) (chooseRawMixedBatch 7412 (savedRawMixedLayer mdmlmPhaseRows8_17) (savedRawMixedLayer mdmlmPhaseRows8_18))) (chooseRawMixedBatch 11609 (savedRawMixedLayer mdmlmPhaseRows8_19) (chooseRawMixedBatch 17731 (savedRawMixedLayer mdmlmPhaseRows8_20) (savedRawMixedLayer mdmlmPhaseRows8_21))))))

theorem mdmlmPhaseLayer8_sound : ∀ c, (mdmlmPhaseLayer8 c).Sound 8 c :=
  (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_0_sound mdmlmPhaseRows8_1_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows8_2_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_3_sound mdmlmPhaseRows8_4_sound))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_5_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_6_sound mdmlmPhaseRows8_7_sound)) (chooseRawMixedBatch_sound mdmlmPhaseRows8_8_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_9_sound mdmlmPhaseRows8_10_sound)))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_11_sound mdmlmPhaseRows8_12_sound) (chooseRawMixedBatch_sound mdmlmPhaseRows8_13_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_14_sound mdmlmPhaseRows8_15_sound))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_16_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_17_sound mdmlmPhaseRows8_18_sound)) (chooseRawMixedBatch_sound mdmlmPhaseRows8_19_sound (chooseRawMixedBatch_sound mdmlmPhaseRows8_20_sound mdmlmPhaseRows8_21_sound)))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
