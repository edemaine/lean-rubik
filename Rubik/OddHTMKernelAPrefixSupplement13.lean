module

public import Rubik.OddHTMKernelAPrefixSupplement13Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixSupplement13 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 35458 (chooseLaneBatch 23337 (CosetSolutionWord.savedLanes aPrefixWords13_0) (CosetSolutionWord.savedLanes aPrefixWords13_1)) (chooseLaneBatch 39010 (CosetSolutionWord.savedLanes aPrefixWords13_2) (CosetSolutionWord.savedLanes aPrefixWords13_3)))

theorem aPrefixSupplement13_sound : ∀ c, RowSound 13 c (packSavedLanes (aPrefixSupplement13 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound aPrefixWords13_0_sound aPrefixWords13_1_sound) (chooseLaneBatch_sound aPrefixWords13_2_sound aPrefixWords13_3_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
