module

public import Rubik.OddHTMKernelAPrefixSupplement9Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixSupplement9 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 21979 (chooseLaneBatch 8868 (CosetSolutionWord.savedLanes aPrefixWords9_0) (CosetSolutionWord.savedLanes aPrefixWords9_1)) (chooseLaneBatch 33825 (CosetSolutionWord.savedLanes aPrefixWords9_2) (CosetSolutionWord.savedLanes aPrefixWords9_3)))

theorem aPrefixSupplement9_sound : ∀ c, RowSound 9 c (packSavedLanes (aPrefixSupplement9 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound aPrefixWords9_0_sound aPrefixWords9_1_sound) (chooseLaneBatch_sound aPrefixWords9_2_sound aPrefixWords9_3_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
