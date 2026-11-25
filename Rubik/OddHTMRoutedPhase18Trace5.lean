module

public import Rubik.OddHTMRoutedPhase18Trace5Part0
public import Rubik.OddHTMRoutedPhase18Trace5Part1
public import Rubik.OddHTMRoutedPhase18Trace5Part2
public import Rubik.OddHTMRoutedPhase18Trace5Part3
public import Rubik.OddHTMRoutedPhase18Trace5Part4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase18Layer5 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 20386 (chooseLaneBatch 10261 (chooseLaneBatch 4007 (chooseLaneBatch 1982 (savedLaneLayer phase18Rows5_0) (savedLaneLayer phase18Rows5_1)) (chooseLaneBatch 6385 (savedLaneLayer phase18Rows5_2) (chooseLaneBatch 8269 (savedLaneLayer phase18Rows5_3) (savedLaneLayer phase18Rows5_4)))) (chooseLaneBatch 14449 (chooseLaneBatch 12585 (savedLaneLayer phase18Rows5_5) (savedLaneLayer phase18Rows5_6)) (chooseLaneBatch 16324 (savedLaneLayer phase18Rows5_7) (chooseLaneBatch 18451 (savedLaneLayer phase18Rows5_8) (savedLaneLayer phase18Rows5_9))))) (chooseLaneBatch 30749 (chooseLaneBatch 24550 (chooseLaneBatch 22371 (savedLaneLayer phase18Rows5_10) (savedLaneLayer phase18Rows5_11)) (chooseLaneBatch 26788 (savedLaneLayer phase18Rows5_12) (chooseLaneBatch 28582 (savedLaneLayer phase18Rows5_13) (savedLaneLayer phase18Rows5_14)))) (chooseLaneBatch 34974 (chooseLaneBatch 32944 (savedLaneLayer phase18Rows5_15) (savedLaneLayer phase18Rows5_16)) (chooseLaneBatch 36740 (savedLaneLayer phase18Rows5_17) (chooseLaneBatch 38627 (savedLaneLayer phase18Rows5_18) (savedLaneLayer phase18Rows5_19))))))

theorem phase18Layer5_sound : ∀ c, RowSound 5 c (packSavedLanes (phase18Layer5 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows5_0_sound phase18Rows5_1_sound) (chooseLaneBatch_sound phase18Rows5_2_sound (chooseLaneBatch_sound phase18Rows5_3_sound phase18Rows5_4_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows5_5_sound phase18Rows5_6_sound) (chooseLaneBatch_sound phase18Rows5_7_sound (chooseLaneBatch_sound phase18Rows5_8_sound phase18Rows5_9_sound)))) (chooseLaneBatch_sound (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows5_10_sound phase18Rows5_11_sound) (chooseLaneBatch_sound phase18Rows5_12_sound (chooseLaneBatch_sound phase18Rows5_13_sound phase18Rows5_14_sound))) (chooseLaneBatch_sound (chooseLaneBatch_sound phase18Rows5_15_sound phase18Rows5_16_sound) (chooseLaneBatch_sound phase18Rows5_17_sound (chooseLaneBatch_sound phase18Rows5_18_sound phase18Rows5_19_sound)))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
