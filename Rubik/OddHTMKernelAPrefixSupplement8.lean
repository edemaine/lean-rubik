module

public import Rubik.OddHTMKernelAPrefixSupplement8Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixSupplement8 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 10496 (CosetSolutionWord.savedLanes aPrefixWords8_0) (chooseLaneBatch 27703 (CosetSolutionWord.savedLanes aPrefixWords8_1) (CosetSolutionWord.savedLanes aPrefixWords8_2)))

theorem aPrefixSupplement8_sound : ∀ c, RowSound 8 c (packSavedLanes (aPrefixSupplement8 c)) :=
  (chooseLaneBatch_sound aPrefixWords8_0_sound (chooseLaneBatch_sound aPrefixWords8_1_sound aPrefixWords8_2_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
