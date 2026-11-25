module

public import Rubik.OddHTMRoutedPhase18Trace16Part0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase18Layer16 : Fin 40320 → SavedLanes :=
  (savedLaneLayer (phase18Rows16_0.map Prod.fst))

theorem phase18Layer16_sound : ∀ c, RowSound 16 c (packSavedLanes (phase18Layer16 c)) :=
  phase18Rows16_0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
