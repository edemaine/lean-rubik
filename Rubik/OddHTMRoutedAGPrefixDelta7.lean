module

public import Rubik.OddHTMRoutedAGPrefixDelta7Part0
public import Rubik.OddHTMRoutedAGPrefixDelta7Part1
public import Rubik.OddHTMRoutedAGPrefixDelta7Part2
public import Rubik.OddHTMRoutedAGPrefixDelta7Part3
public import Rubik.OddHTMRoutedAGPrefixDelta7Part4
public import Rubik.OddHTMRoutedAGPrefixDelta7Part5
public import Rubik.OddHTMRoutedAGPrefixDelta7Part6
public import Rubik.OddHTMRoutedAGPrefixDelta7Part7
public import Rubik.OddHTMRoutedAGPrefixDelta7Part8
public import Rubik.OddHTMRoutedAGPrefixDelta7Part9
public import Rubik.OddHTMRoutedAGPrefixDelta7Part10
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedDepthFourAHAGDelta7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def agPrefixAdded7 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 20662 (chooseLaneBatch 9731 (chooseLaneBatch 4737 (chooseLaneBatch 1971 (chooseLaneBatch 747 (savedLaneLayer (agPrefixDeltaRows7_0.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_1.map Prod.fst))) (chooseLaneBatch 2984 (savedLaneLayer (agPrefixDeltaRows7_2.map Prod.fst)) (chooseLaneBatch 3843 (savedLaneLayer (agPrefixDeltaRows7_3.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_4.map Prod.fst))))) (chooseLaneBatch 6797 (chooseLaneBatch 5813 (savedLaneLayer (agPrefixDeltaRows7_5.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_6.map Prod.fst))) (chooseLaneBatch 7914 (savedLaneLayer (agPrefixDeltaRows7_7.map Prod.fst)) (chooseLaneBatch 8692 (savedLaneLayer (agPrefixDeltaRows7_8.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_9.map Prod.fst)))))) (chooseLaneBatch 14706 (chooseLaneBatch 11801 (chooseLaneBatch 10496 (savedLaneLayer (agPrefixDeltaRows7_10.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_11.map Prod.fst))) (chooseLaneBatch 12681 (savedLaneLayer (agPrefixDeltaRows7_12.map Prod.fst)) (chooseLaneBatch 13680 (savedLaneLayer (agPrefixDeltaRows7_13.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_14.map Prod.fst))))) (chooseLaneBatch 17738 (chooseLaneBatch 15784 (savedLaneLayer (agPrefixDeltaRows7_15.map Prod.fst)) (chooseLaneBatch 16701 (savedLaneLayer (agPrefixDeltaRows7_16.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_17.map Prod.fst)))) (chooseLaneBatch 18642 (savedLaneLayer (agPrefixDeltaRows7_18.map Prod.fst)) (chooseLaneBatch 19677 (savedLaneLayer (agPrefixDeltaRows7_19.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_20.map Prod.fst))))))) (chooseLaneBatch 30396 (chooseLaneBatch 25690 (chooseLaneBatch 22649 (chooseLaneBatch 21588 (savedLaneLayer (agPrefixDeltaRows7_21.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_22.map Prod.fst))) (chooseLaneBatch 23722 (savedLaneLayer (agPrefixDeltaRows7_23.map Prod.fst)) (chooseLaneBatch 24836 (savedLaneLayer (agPrefixDeltaRows7_24.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_25.map Prod.fst))))) (chooseLaneBatch 27584 (chooseLaneBatch 26866 (savedLaneLayer (agPrefixDeltaRows7_26.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_27.map Prod.fst))) (chooseLaneBatch 28399 (savedLaneLayer (agPrefixDeltaRows7_28.map Prod.fst)) (chooseLaneBatch 29466 (savedLaneLayer (agPrefixDeltaRows7_29.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_30.map Prod.fst)))))) (chooseLaneBatch 35557 (chooseLaneBatch 32474 (chooseLaneBatch 31576 (savedLaneLayer (agPrefixDeltaRows7_31.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_32.map Prod.fst))) (chooseLaneBatch 33797 (savedLaneLayer (agPrefixDeltaRows7_33.map Prod.fst)) (chooseLaneBatch 34616 (savedLaneLayer (agPrefixDeltaRows7_34.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_35.map Prod.fst))))) (chooseLaneBatch 38064 (chooseLaneBatch 36464 (savedLaneLayer (agPrefixDeltaRows7_36.map Prod.fst)) (chooseLaneBatch 37360 (savedLaneLayer (agPrefixDeltaRows7_37.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_38.map Prod.fst)))) (chooseLaneBatch 39140 (savedLaneLayer (agPrefixDeltaRows7_39.map Prod.fst)) (chooseLaneBatch 40210 (savedLaneLayer (agPrefixDeltaRows7_40.map Prod.fst)) (savedLaneLayer (agPrefixDeltaRows7_41.map Prod.fst))))))))

theorem agPrefixAdded7_sound : ∀ c, RowSound 7 c (packSavedLanes (agPrefixAdded7 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_0_sound agPrefixDeltaRows7_1_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_2_sound (chooseLaneBatch_sound agPrefixDeltaRows7_3_sound agPrefixDeltaRows7_4_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_5_sound agPrefixDeltaRows7_6_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_7_sound (chooseLaneBatch_sound agPrefixDeltaRows7_8_sound agPrefixDeltaRows7_9_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_10_sound agPrefixDeltaRows7_11_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_12_sound (chooseLaneBatch_sound agPrefixDeltaRows7_13_sound agPrefixDeltaRows7_14_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_15_sound (chooseLaneBatch_sound agPrefixDeltaRows7_16_sound agPrefixDeltaRows7_17_sound)) (chooseLaneBatch_sound agPrefixDeltaRows7_18_sound (chooseLaneBatch_sound agPrefixDeltaRows7_19_sound agPrefixDeltaRows7_20_sound))))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_21_sound agPrefixDeltaRows7_22_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_23_sound (chooseLaneBatch_sound agPrefixDeltaRows7_24_sound agPrefixDeltaRows7_25_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_26_sound agPrefixDeltaRows7_27_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_28_sound (chooseLaneBatch_sound agPrefixDeltaRows7_29_sound agPrefixDeltaRows7_30_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_31_sound agPrefixDeltaRows7_32_sound) (chooseLaneBatch_sound agPrefixDeltaRows7_33_sound (chooseLaneBatch_sound agPrefixDeltaRows7_34_sound agPrefixDeltaRows7_35_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound agPrefixDeltaRows7_36_sound (chooseLaneBatch_sound agPrefixDeltaRows7_37_sound agPrefixDeltaRows7_38_sound)) (chooseLaneBatch_sound agPrefixDeltaRows7_39_sound (chooseLaneBatch_sound agPrefixDeltaRows7_40_sound agPrefixDeltaRows7_41_sound))))))

noncomputable def agPrefixLayer7 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (depthFourAHAGLayer7 c) (agPrefixAdded7 c)

theorem agPrefixLayer7_sound (c : Fin 40320) : RowSound 7 c (packSavedLanes (agPrefixLayer7 c)) :=
  (depthFourAHAGLayer7_sound c).merge_lanes (agPrefixAdded7_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
