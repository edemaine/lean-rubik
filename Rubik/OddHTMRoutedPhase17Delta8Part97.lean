module

public import Rubik.OddHTMRoutedPhase17Delta7
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17DeltaRows8_388 : List (SavedLaneRow × Nat) := [
  (⟨40311, #v[(0), (0), (0), (Nat.lor (Nat.shiftLeft 1 3697) (Nat.shiftLeft 1 20141)), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 10178), (Nat.lor (Nat.shiftLeft 1 4663) (Nat.shiftLeft 1 9621)), (0), (0), (decodePositions 4 0x9d5a1340824c102595), (Nat.lor (Nat.shiftLeft 1 4663) (Nat.shiftLeft 1 9621)), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 3697) (Nat.shiftLeft 1 20141)), (Nat.shiftLeft 1 9621), (0), (0), (0)], [(4, 34335), (5, 38149), (9, 39405)]⟩, 0x2004000000000002004000000108000000000000000800000000),
  (⟨40316, #v[(0), (0), (0), (0), (0), (Nat.shiftLeft 1 12663), (0), (0), (0), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 13137) (Nat.shiftLeft 1 18873)), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(6, 38427)]⟩, 0x10000000000000000000100000000000000),
  (⟨40317, #v[(0), (decodePositions 8 0x7fb40d428191c018dc029640433404bc803d0), (0), (0), (0), (decodePositions 3 0x133e424f302ca4), (0), (0), (decodePositions 5 0x33bc065c60308405ff80543), (decodePositions 9 0x3ee907a440eb4c14d2814b2017cc02ecc04bc800d9), (decodePositions 4 0x8ed60e2ec19c700562), (decodePositions 15 0xfd901f7483cd4079300eb4c1a8503308064700c3e41737028f4031b80308005f200979), (0), (Nat.shiftLeft 1 18851), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 1348) (Nat.shiftLeft 1 13924)), (decodePositions 4 0x99f21268c1c5d80543), (0), (0), (0), (0)], [(0, 22585), (1, 36741), (2, 16768), (3, 10912), (4, 34341), (5, 38156), (7, 35697), (8, 5744)]⟩, 0x2400800000000000100041c304100400000090000000060c00)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem phase17DeltaRows8_388_checked : (phase17DeltaRows8_388.all fun (r, mask) => r.checkSelected mask phase17Layer7) = true := by
  decide +kernel

theorem phase17DeltaRows8_388_sound : ∀ c, RowSound 8 c (packSavedLanes (savedLaneLayer (phase17DeltaRows8_388.map Prod.fst) c)) :=
  savedLaneLayer_selected_sound phase17Layer7_sound phase17DeltaRows8_388_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
