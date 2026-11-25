module

public import Rubik.OddHTMRoutedPhase18Trace15
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase18Rows16_0 : List (SavedLaneRow × Nat) := [
  (⟨147, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 235), (1, 15987), (2, 40), (3, 526), (4, 628)]⟩, 0x1c1705c0701c0701c0701c0701c0701c1701c1f01c0701c0701c0701c07),
  (⟨158, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 226), (1, 15998), (2, 44), (3, 509), (4, 647), (5, 22500), (6, 27518), (7, 8100), (8, 4716), (9, 30374)]⟩, 0x1fdf07f1fc7c0701f1f01f1fc7c0701f9f03f3fc7c8fcfc0fc7c0f01f1f),
  (⟨350, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 634), (1, 16190), (2, 260), (3, 269), (4, 314), (5, 22788), (8, 4671)]⟩, 0x3d1f03d1b46c0f03d1f03d1f47c0f03d3f03d1f47c0f46c0f47c1f03d1b),
  (⟨761, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 822), (1, 15161), (2, 4127), (3, 4949), (4, 1586)]⟩, 0x1c0703c1305c0701c0701c1301c0f03c0f01c0700c0700c0700c0f01c07),
  (⟨784, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 799), (1, 15184), (3, 4979)]⟩, 0xc0b00c0b02c0300c0b00c0b02c030040b00c0b02c0302c0302c0300c0b),
  (⟨920, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 901), (1, 15320), (2, 3704), (3, 4811), (4, 2147)]⟩, 0xc0300c0b00c1705c1701c0304c1707c0f01c0f00c1700c1301c0300c13),
  (⟨2759, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 4708), (1, 17876), (2, 2783), (3, 2294), (4, 2255), (6, 25799), (7, 5635), (8, 2675), (9, 31556)]⟩, 0x1d1f03d1fc7c0703f5f01ddfd7c0f11d1f01ddf67c0fe7c0747c0703d1f),
  (⟨5369, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 5694), (1, 11837), (2, 5381), (3, 5294), (4, 5324)]⟩, 0x3c1701c1f05c0701c1701c1707c0703c1f01c1707c1f07c0705c1f03c17),
  (⟨6280, (Vector.replicate 24 (2 ^ 20160 - 1)), [(0, 6223), (1, 10588)]⟩, 0x40100401004010040100401004030040100c0100401004010040100401)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem phase18Rows16_0_checked : (phase18Rows16_0.all fun (r, mask) => r.checkSelected mask phase18Layer15) = true := by
  decide +kernel

theorem phase18Rows16_0_sound : ∀ c, RowSound 16 c (packSavedLanes (savedLaneLayer (phase18Rows16_0.map Prod.fst) c)) :=
  savedLaneLayer_selected_sound phase18Layer15_sound phase18Rows16_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
