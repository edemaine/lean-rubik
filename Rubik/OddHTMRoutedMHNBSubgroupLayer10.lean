module

public import Rubik.OddHTMRoutedMDMLMLayer10WithAPCQI
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part0
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part1
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part2
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part3
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part4
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part5
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part6
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part7
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part8
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part9
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part10
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part11
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part12
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part13
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part14
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part15
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part16
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part17
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part18
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part19
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part20
public import Rubik.OddHTMRoutedMHNBSubgroupLayer10Part21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mhnbPhaseLayer10 (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer10WithAPCQI c).union ((chooseRawMixedBatch 5372 (chooseRawMixedBatch 1359 (chooseRawMixedBatch 738 (chooseRawMixedBatch 288 (savedRawMixedLayer mhnbReplayRows10_0) (savedRawMixedLayer mhnbReplayRows10_1)) (chooseRawMixedBatch 1043 (savedRawMixedLayer mhnbReplayRows10_2) (chooseRawMixedBatch 1193 (savedRawMixedLayer mhnbReplayRows10_3) (savedRawMixedLayer mhnbReplayRows10_4)))) (chooseRawMixedBatch 2026 (chooseRawMixedBatch 1449 (savedRawMixedLayer mhnbReplayRows10_5) (chooseRawMixedBatch 1884 (savedRawMixedLayer mhnbReplayRows10_6) (savedRawMixedLayer mhnbReplayRows10_7))) (chooseRawMixedBatch 2248 (savedRawMixedLayer mhnbReplayRows10_8) (chooseRawMixedBatch 3507 (savedRawMixedLayer mhnbReplayRows10_9) (savedRawMixedLayer mhnbReplayRows10_10))))) (chooseRawMixedBatch 7397 (chooseRawMixedBatch 6113 (chooseRawMixedBatch 5854 (savedRawMixedLayer mhnbReplayRows10_11) (savedRawMixedLayer mhnbReplayRows10_12)) (chooseRawMixedBatch 6346 (savedRawMixedLayer mhnbReplayRows10_13) (chooseRawMixedBatch 6903 (savedRawMixedLayer mhnbReplayRows10_14) (savedRawMixedLayer mhnbReplayRows10_15)))) (chooseRawMixedBatch 11733 (chooseRawMixedBatch 7783 (savedRawMixedLayer mhnbReplayRows10_16) (chooseRawMixedBatch 8598 (savedRawMixedLayer mhnbReplayRows10_17) (savedRawMixedLayer mhnbReplayRows10_18))) (chooseRawMixedBatch 15860 (savedRawMixedLayer mhnbReplayRows10_19) (chooseRawMixedBatch 29424 (savedRawMixedLayer mhnbReplayRows10_20) (savedRawMixedLayer mhnbReplayRows10_21)))))) c)

theorem mhnbPhaseLayer10_sound (c : Fin 40320) : (mhnbPhaseLayer10 c).Sound 10 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer10WithAPCQI_sound c) ((chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows10_0_sound mhnbReplayRows10_1_sound) (chooseRawMixedBatch_sound mhnbReplayRows10_2_sound (chooseRawMixedBatch_sound mhnbReplayRows10_3_sound mhnbReplayRows10_4_sound))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows10_5_sound (chooseRawMixedBatch_sound mhnbReplayRows10_6_sound mhnbReplayRows10_7_sound)) (chooseRawMixedBatch_sound mhnbReplayRows10_8_sound (chooseRawMixedBatch_sound mhnbReplayRows10_9_sound mhnbReplayRows10_10_sound)))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows10_11_sound mhnbReplayRows10_12_sound) (chooseRawMixedBatch_sound mhnbReplayRows10_13_sound (chooseRawMixedBatch_sound mhnbReplayRows10_14_sound mhnbReplayRows10_15_sound))) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows10_16_sound (chooseRawMixedBatch_sound mhnbReplayRows10_17_sound mhnbReplayRows10_18_sound)) (chooseRawMixedBatch_sound mhnbReplayRows10_19_sound (chooseRawMixedBatch_sound mhnbReplayRows10_20_sound mhnbReplayRows10_21_sound))))) c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
