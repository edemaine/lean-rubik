module

public import Rubik.OddHTMRoutedPhase17Delta5
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

noncomputable def phase17DeltaRows6_44 : List (SavedLaneRow × Nat) := [
  (⟨39889, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 2698), (0)], [(4, 34138)]⟩, 0x100000000000000000000000000000000000000000000000000000000),
  (⟨39905, #v[(0), (Nat.shiftLeft 1 19037), (Nat.lor (Nat.shiftLeft 1 2698) (Nat.shiftLeft 1 12417)), (0), (0), (0), (Nat.shiftLeft 1 2698), (0), (0), (0), (Nat.shiftLeft 1 18781), (decodePositions 3 0xe47c184080a8a), (Nat.lor (Nat.shiftLeft 1 12417) (Nat.shiftLeft 1 19037)), (0), (Nat.shiftLeft 1 18730), (0), (Nat.shiftLeft 1 18730), (Nat.shiftLeft 1 18721), (0), (0), (0), (0), (0), (0)], [(1, 37023), (3, 11094), (4, 34131), (6, 38631), (8, 5297), (9, 38948)]⟩, 0x8100004000102808080000000002000000010200800),
  (⟨39918, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18802), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 16844), (0), (0), (Nat.shiftLeft 1 16844), (0), (0), (0), (0)], [(3, 11050)]⟩, 0x2000000080000000000000080000000000000000000000000),
  (⟨40015, #v[(0), (0), (0), (Nat.shiftLeft 1 18992), (0), (Nat.shiftLeft 1 14578), (0), (Nat.lor (Nat.shiftLeft 1 14578) (Nat.shiftLeft 1 18994)), (decodePositions 6 0x251904a30074980e3c0185802f56), (0), (0), (0), (0), (decodePositions 6 0x25c604a30083e0102581c79038f0), (0), (0), (Nat.shiftLeft 1 18992), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18994), (0)], [(0, 22888), (1, 37103), (2, 16998), (3, 11270), (4, 34222)]⟩, 0x40000000000000020000004c00000000000702000040000080000000),
  (⟨40024, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (decodePositions 4 0x945011aa820f400f0e), (0), (0), (decodePositions 3 0x128a020f400f0e), (0), (Nat.lor (Nat.shiftLeft 1 18985) (Nat.shiftLeft 1 18993)), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(2, 17013), (3, 11275), (6, 38870)]⟩, 0x480000c000000300000000000000000000000),
  (⟨40040, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18982), (0), (0), (Nat.shiftLeft 1 2804), (0), (0), (0), (0)], [(3, 11181), (4, 34259)]⟩, 0x2000000100000000000000000000000000000000000000000),
  (⟨40098, #v[(0), (0), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 4978) (Nat.shiftLeft 1 14729)), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(1, 37309), (9, 39492)]⟩, 0x202000000000000000),
  (⟨40177, #v[(0), (0), (0), (0), (0), (Nat.shiftLeft 1 314), (0), (0), (Nat.shiftLeft 1 314), (0), (0), (0), (0), (Nat.shiftLeft 1 18791), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18791), (0)], [(2, 17161), (4, 33913)]⟩, 0x40000000000000000000004000000000000400000040000000000000),
  (⟨40184, #v[(0), (0), (0), (0), (Nat.shiftLeft 1 11864), (Nat.lor (Nat.shiftLeft 1 16874) (Nat.shiftLeft 1 18995)), (0), (0), (Nat.lor (Nat.shiftLeft 1 16874) (Nat.shiftLeft 1 18995)), (Nat.shiftLeft 1 11864), (0), (0), (Nat.lor (Nat.shiftLeft 1 13971) (Nat.shiftLeft 1 19594)), (Nat.lor (Nat.shiftLeft 1 16874) (Nat.shiftLeft 1 18995)), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 16874) (Nat.shiftLeft 1 18995)), (Nat.shiftLeft 1 19594)], [(2, 17168), (4, 33920)]⟩, 0x10140000000000000000000005010000000101400000050100000000000),
  (⟨40193, #v[(0), (0), (0), (0), (0), (Nat.shiftLeft 1 2834), (0), (0), (Nat.shiftLeft 1 2834), (0), (0), (0), (0), (Nat.shiftLeft 1 18731), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18731), (0), (0), (Nat.shiftLeft 1 18731), (0)], [(0, 22710), (2, 17177), (4, 33929)]⟩, 0x40000000400000000000004000000000000400000040000000000000),
  (⟨40198, #v[(0), (decodePositions 3 0x107a81cc1838f3), (Nat.lor (Nat.shiftLeft 1 14723) (Nat.shiftLeft 1 18995)), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 12458) (Nat.shiftLeft 1 18995)), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 14714) (Nat.shiftLeft 1 14723)), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 18938) (Nat.shiftLeft 1 18947)), (0), (decodePositions 3 0x127e820f503983), (decodePositions 5 0x4a3309406127e81c79830aa), (0), (0), (Nat.lor (Nat.shiftLeft 1 12458) (Nat.shiftLeft 1 18947)), (0), (0)], [(0, 22709), (1, 37294), (2, 17182), (3, 10935), (4, 33934), (6, 38664)]⟩, 0x200000007020000400000000010000000000001000000001110800),
  (⟨40210, #v[(0), (0), (0), (Nat.shiftLeft 1 16603), (0), (Nat.shiftLeft 1 16603), (0), (Nat.shiftLeft 1 18849), (Nat.shiftLeft 1 18849), (0), (0), (0), (0), (Nat.shiftLeft 1 16603), (Nat.shiftLeft 1 18849), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18849), (0)], [(0, 22574), (3, 10882), (6, 38422)]⟩, 0x80000000000000000000802000000000004000400100000200000000),
  (⟨40246, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 2563), (0), (0), (0), (0), (0), (0), (0)], [(2, 16719)]⟩, 0x40000000000000000000000000000000000000000),
  (⟨40254, #v[(0), (0), (0), (0), (0), (Nat.shiftLeft 1 14443), (0), (Nat.lor (Nat.shiftLeft 1 14443) (Nat.shiftLeft 1 18862)), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 18862), (0)], [(0, 22649), (1, 36790), (2, 16735), (4, 34390)]⟩, 0x40000000000000000000000000000000000000c00040000000000000),
  (⟨40269, #v[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (Nat.lor (Nat.shiftLeft 1 3058) (Nat.shiftLeft 1 18034)), (0), (0), (0), (0), (0)], [(1, 36776), (9, 39412)]⟩, 0x202000000000000000000000000000000000000000000000),
  (⟨40296, #v[(0), (0), (0), (0), (0), (0), (0), (0), (Nat.shiftLeft 1 27), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)], [(2, 16753)]⟩, 0x400000000000000000000)
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem phase17DeltaRows6_44_checked : (phase17DeltaRows6_44.all fun (r, mask) => r.checkSelected mask phase17Layer5) = true := by
  decide +kernel

theorem phase17DeltaRows6_44_sound : ∀ c, RowSound 6 c (packSavedLanes (savedLaneLayer (phase17DeltaRows6_44.map Prod.fst) c)) :=
  savedLaneLayer_selected_sound phase17Layer5_sound phase17DeltaRows6_44_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
