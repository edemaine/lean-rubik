module

public import Rubik.OddHTMRoutedPhase18Trace1Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase18Layer1 : Fin 40320 → SavedLanes :=
  (savedLaneLayer phase18Rows1_0)

theorem phase18Layer1_sound : ∀ c, RowSound 1 c (packSavedLanes (phase18Layer1 c)) :=
  phase18Rows1_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
