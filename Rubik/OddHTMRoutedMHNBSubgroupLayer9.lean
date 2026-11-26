module

public import Rubik.OddHTMRoutedMDMLMLayer9WithAPCQI
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part0
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part1
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part2
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part3
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part4
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part5
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part6
public import Rubik.OddHTMRoutedMHNBSubgroupLayer9Part7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mhnbPhaseLayer9 (c : Fin 40320) : RawMixedRow :=
  (mdmlmPhaseLayer9WithAPCQI c).union ((chooseRawMixedBatch 5903 (chooseRawMixedBatch 1452 (chooseRawMixedBatch 1034 (savedRawMixedLayer mhnbReplayRows9_0) (savedRawMixedLayer mhnbReplayRows9_1)) (chooseRawMixedBatch 2587 (savedRawMixedLayer mhnbReplayRows9_2) (savedRawMixedLayer mhnbReplayRows9_3))) (chooseRawMixedBatch 8929 (chooseRawMixedBatch 6955 (savedRawMixedLayer mhnbReplayRows9_4) (savedRawMixedLayer mhnbReplayRows9_5)) (chooseRawMixedBatch 17612 (savedRawMixedLayer mhnbReplayRows9_6) (savedRawMixedLayer mhnbReplayRows9_7)))) c)

theorem mhnbPhaseLayer9_sound (c : Fin 40320) : (mhnbPhaseLayer9 c).Sound 9 c :=
  RawMixedRow.union_sound (mdmlmPhaseLayer9WithAPCQI_sound c) ((chooseRawMixedBatch_sound (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows9_0_sound mhnbReplayRows9_1_sound) (chooseRawMixedBatch_sound mhnbReplayRows9_2_sound mhnbReplayRows9_3_sound)) (chooseRawMixedBatch_sound (chooseRawMixedBatch_sound mhnbReplayRows9_4_sound mhnbReplayRows9_5_sound) (chooseRawMixedBatch_sound mhnbReplayRows9_6_sound mhnbReplayRows9_7_sound))) c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
