module

public import Rubik.OddHTMKernelAPrefixSupplement12Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixSupplement12 : Fin 40320 → SavedLanes :=
  (CosetSolutionWord.savedLanes aPrefixWords12_0)

theorem aPrefixSupplement12_sound : ∀ c, RowSound 12 c (packSavedLanes (aPrefixSupplement12 c)) :=
  aPrefixWords12_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
