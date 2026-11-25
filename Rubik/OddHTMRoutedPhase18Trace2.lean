module

public import Rubik.OddHTMRoutedPhase18Trace2Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase18Layer2 : Fin 40320 → SavedLanes :=
  (savedLaneLayer phase18Rows2_0)

theorem phase18Layer2_sound : ∀ c, RowSound 2 c (packSavedLanes (phase18Layer2 c)) :=
  phase18Rows2_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
