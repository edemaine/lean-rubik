module

public import Rubik.OddHTMRoutedPhase18Trace2
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17DeltaRows3_0 : List (SavedLaneRow × Nat) := [
  (⟨34868, #v[(0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 2590), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(3, 16128)]⟩, 0x8000000000000000)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem phase17DeltaRows3_0_checked : (phase17DeltaRows3_0.all fun (r, mask) => r.checkSelected mask phase18Layer2) = true := by
  decide +kernel

theorem phase17DeltaRows3_0_sound : ∀ c, RowSound 3 c (packSavedLanes (savedLaneLayer (phase17DeltaRows3_0.map Prod.fst) c)) :=
  savedLaneLayer_selected_sound phase18Layer2_sound phase17DeltaRows3_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
