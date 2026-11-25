module

public import Rubik.OddHTMKernelAPrefixSupplement10Part0
public import Rubik.OddHTMKernelAPrefixSupplement10Part1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixSupplement10 : Fin 40320 → SavedLanes :=
  (chooseLaneBatch 17956 (chooseLaneBatch 9905 (CosetSolutionWord.savedLanes aPrefixWords10_0) (CosetSolutionWord.savedLanes aPrefixWords10_1)) (chooseLaneBatch 24761 (CosetSolutionWord.savedLanes aPrefixWords10_2) (chooseLaneBatch 33256 (CosetSolutionWord.savedLanes aPrefixWords10_3) (CosetSolutionWord.savedLanes aPrefixWords10_4))))

theorem aPrefixSupplement10_sound : ∀ c, RowSound 10 c (packSavedLanes (aPrefixSupplement10 c)) :=
  (chooseLaneBatch_sound (chooseLaneBatch_sound aPrefixWords10_0_sound aPrefixWords10_1_sound) (chooseLaneBatch_sound aPrefixWords10_2_sound (chooseLaneBatch_sound aPrefixWords10_3_sound aPrefixWords10_4_sound)))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
