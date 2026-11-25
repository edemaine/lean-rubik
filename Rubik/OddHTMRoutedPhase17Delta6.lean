module

public import Rubik.OddHTMRoutedPhase17Delta6Part0
public import Rubik.OddHTMRoutedPhase17Delta6Part1
public import Rubik.OddHTMRoutedPhase17Delta6Part2
public import Rubik.OddHTMRoutedPhase17Delta6Part3
public import Rubik.OddHTMRoutedPhase17Delta6Part4
public import Rubik.OddHTMRoutedPhase17Delta6Part5
public import Rubik.OddHTMRoutedPhase17Delta6Part6
public import Rubik.OddHTMRoutedPhase17Delta6Part7
public import Rubik.OddHTMRoutedPhase17Delta6Part8
public import Rubik.OddHTMRoutedPhase17Delta6Part9
public import Rubik.OddHTMRoutedPhase17Delta6Part10
public import Rubik.OddHTMRoutedPhase17Delta6Part11
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhase18Trace6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17Added6 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 19698 (chooseLaneBatch 9961 (chooseLaneBatch 4550 (chooseLaneBatch 1709 (chooseLaneBatch 692 (savedLaneLayer (phase17DeltaRows6_0.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_1.map Prod.fst))) (chooseLaneBatch 2686 (savedLaneLayer (phase17DeltaRows6_2.map Prod.fst)) (chooseLaneBatch 3624 (savedLaneLayer (phase17DeltaRows6_3.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_4.map Prod.fst))))) (chooseLaneBatch 7414 (chooseLaneBatch 5474 (savedLaneLayer (phase17DeltaRows6_5.map Prod.fst)) (chooseLaneBatch 6547 (savedLaneLayer (phase17DeltaRows6_6.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_7.map Prod.fst)))) (chooseLaneBatch 8309 (savedLaneLayer (phase17DeltaRows6_8.map Prod.fst)) (chooseLaneBatch 9080 (savedLaneLayer (phase17DeltaRows6_9.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_10.map Prod.fst)))))) (chooseLaneBatch 14430 (chooseLaneBatch 11952 (chooseLaneBatch 10882 (savedLaneLayer (phase17DeltaRows6_11.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_12.map Prod.fst))) (chooseLaneBatch 12928 (savedLaneLayer (phase17DeltaRows6_13.map Prod.fst)) (chooseLaneBatch 13786 (savedLaneLayer (phase17DeltaRows6_14.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_15.map Prod.fst))))) (chooseLaneBatch 17105 (chooseLaneBatch 15450 (savedLaneLayer (phase17DeltaRows6_16.map Prod.fst)) (chooseLaneBatch 16139 (savedLaneLayer (phase17DeltaRows6_17.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_18.map Prod.fst)))) (chooseLaneBatch 17998 (savedLaneLayer (phase17DeltaRows6_19.map Prod.fst)) (chooseLaneBatch 18858 (savedLaneLayer (phase17DeltaRows6_20.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_21.map Prod.fst))))))) (chooseLaneBatch 29994 (chooseLaneBatch 24402 (chooseLaneBatch 21677 (chooseLaneBatch 20795 (savedLaneLayer (phase17DeltaRows6_22.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_23.map Prod.fst))) (chooseLaneBatch 22420 (savedLaneLayer (phase17DeltaRows6_24.map Prod.fst)) (chooseLaneBatch 23177 (savedLaneLayer (phase17DeltaRows6_25.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_26.map Prod.fst))))) (chooseLaneBatch 27388 (chooseLaneBatch 25354 (savedLaneLayer (phase17DeltaRows6_27.map Prod.fst)) (chooseLaneBatch 26505 (savedLaneLayer (phase17DeltaRows6_28.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_29.map Prod.fst)))) (chooseLaneBatch 28114 (savedLaneLayer (phase17DeltaRows6_30.map Prod.fst)) (chooseLaneBatch 29114 (savedLaneLayer (phase17DeltaRows6_31.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_32.map Prod.fst)))))) (chooseLaneBatch 35359 (chooseLaneBatch 32922 (chooseLaneBatch 31062 (savedLaneLayer (phase17DeltaRows6_33.map Prod.fst)) (chooseLaneBatch 32121 (savedLaneLayer (phase17DeltaRows6_34.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_35.map Prod.fst)))) (chooseLaneBatch 33934 (savedLaneLayer (phase17DeltaRows6_36.map Prod.fst)) (chooseLaneBatch 34777 (savedLaneLayer (phase17DeltaRows6_37.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_38.map Prod.fst))))) (chooseLaneBatch 37861 (chooseLaneBatch 36276 (savedLaneLayer (phase17DeltaRows6_39.map Prod.fst)) (chooseLaneBatch 37103 (savedLaneLayer (phase17DeltaRows6_40.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_41.map Prod.fst)))) (chooseLaneBatch 38799 (savedLaneLayer (phase17DeltaRows6_42.map Prod.fst)) (chooseLaneBatch 39889 (savedLaneLayer (phase17DeltaRows6_43.map Prod.fst)) (savedLaneLayer (phase17DeltaRows6_44.map Prod.fst))))))))

theorem phase17Added6_sound : ∀ c, RowSound 6 c (packSavedLanes (phase17Added6 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_0_sound phase17DeltaRows6_1_sound) (chooseLaneBatch_sound phase17DeltaRows6_2_sound (chooseLaneBatch_sound phase17DeltaRows6_3_sound phase17DeltaRows6_4_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_5_sound (chooseLaneBatch_sound phase17DeltaRows6_6_sound phase17DeltaRows6_7_sound)) (chooseLaneBatch_sound phase17DeltaRows6_8_sound (chooseLaneBatch_sound phase17DeltaRows6_9_sound phase17DeltaRows6_10_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_11_sound phase17DeltaRows6_12_sound) (chooseLaneBatch_sound phase17DeltaRows6_13_sound (chooseLaneBatch_sound phase17DeltaRows6_14_sound phase17DeltaRows6_15_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_16_sound (chooseLaneBatch_sound phase17DeltaRows6_17_sound phase17DeltaRows6_18_sound)) (chooseLaneBatch_sound phase17DeltaRows6_19_sound (chooseLaneBatch_sound phase17DeltaRows6_20_sound phase17DeltaRows6_21_sound))))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_22_sound phase17DeltaRows6_23_sound) (chooseLaneBatch_sound phase17DeltaRows6_24_sound (chooseLaneBatch_sound phase17DeltaRows6_25_sound phase17DeltaRows6_26_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_27_sound (chooseLaneBatch_sound phase17DeltaRows6_28_sound phase17DeltaRows6_29_sound)) (chooseLaneBatch_sound phase17DeltaRows6_30_sound (chooseLaneBatch_sound phase17DeltaRows6_31_sound phase17DeltaRows6_32_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_33_sound (chooseLaneBatch_sound phase17DeltaRows6_34_sound phase17DeltaRows6_35_sound)) (chooseLaneBatch_sound phase17DeltaRows6_36_sound (chooseLaneBatch_sound phase17DeltaRows6_37_sound phase17DeltaRows6_38_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase17DeltaRows6_39_sound (chooseLaneBatch_sound phase17DeltaRows6_40_sound phase17DeltaRows6_41_sound)) (chooseLaneBatch_sound phase17DeltaRows6_42_sound (chooseLaneBatch_sound phase17DeltaRows6_43_sound phase17DeltaRows6_44_sound))))))

noncomputable def phase17Layer6 (c : Fin 40320) : SavedLanes :=
  mergeSavedLanes (phase18Layer6 c) (phase17Added6 c)

theorem phase17Layer6_sound (c : Fin 40320) : RowSound 6 c (packSavedLanes (phase17Layer6 c)) :=
  (phase18Layer6_sound c).merge_lanes (phase17Added6_sound c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
