module

public import Rubik.OddHTMRoutedPhase17Delta3
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def depthFourDeltaRows4_0 : List (SavedLaneRow × Nat) := [
  (⟨15860, #v[(Nat.shiftLeft 1 7928), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(8, 26588)]⟩, 0x100)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem depthFourDeltaRows4_0_checked : (depthFourDeltaRows4_0.all fun (r, mask) => r.checkSelected mask phase17Layer3) = true := by
  decide +kernel

theorem depthFourDeltaRows4_0_sound : ∀ c, RowSound 4 c (packSavedLanes (savedLaneLayer (depthFourDeltaRows4_0.map Prod.fst) c)) :=
  savedLaneLayer_selected_sound phase17Layer3_sound depthFourDeltaRows4_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
