module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_31 : List RawMixedReplayRow := [
  ⟨⟨2074, 0, []⟩, ⟨2074, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12748)), 0, ((Nat.shiftLeft 1 13398)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12748)), 0, 0, ((Nat.shiftLeft 1 28198) ||| (Nat.shiftLeft 1 32130) ||| (Nat.shiftLeft 1 34873)), 0, 0, 0, 0], [⟨(some 2), 873, 0, false, 873⟩, ⟨(some 4), 4830, 10, false, 3020⟩, ⟨(some 5), 22258, 5, true, 2699⟩, ⟨(some 7), 7084, 5, false, 1467⟩], 0x900000002000000000000000400000200000000000000000000000⟩, 0⟩,
  ⟨⟨2076, 0, []⟩, ⟨2076, #v[0, 0, 0, ((Nat.shiftLeft 1 560)), ((Nat.shiftLeft 1 16033) ||| (Nat.shiftLeft 1 37985)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16434) ||| (Nat.shiftLeft 1 38675)), 0, (decodePositions 4 0x13afe0fbb81f5081faf), ((Nat.shiftLeft 1 8111) ||| (Nat.shiftLeft 1 16110) ||| (Nat.shiftLeft 1 37985)), ((Nat.shiftLeft 1 22564) ||| (Nat.shiftLeft 1 37032) ||| (Nat.shiftLeft 1 40142)), 0, 0, 0, ((Nat.shiftLeft 1 29843)), 0, 0, 0, ((Nat.shiftLeft 1 29843)), ((Nat.shiftLeft 1 37032)), ((Nat.shiftLeft 1 16434) ||| (Nat.shiftLeft 1 38675))], [⟨(some 0), 1785, 10, true, 1379⟩, ⟨(some 1), 17197, 12, true, 1379⟩, ⟨(some 2), 883, 0, false, 883⟩, ⟨(some 4), 4837, 10, false, 883⟩, ⟨(some 5), 22260, 2, true, 5854⟩, ⟨(some 7), 7094, 8, true, 5854⟩, ⟨(some 8), 3279, 0, true, 1379⟩, ⟨(some 9), 32389, 3, true, 1379⟩], 0x200010200000000002000000000281222404000800000000000002201000000000⟩, 0⟩,
  ⟨⟨2096, 0, []⟩, ⟨2096, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 52)), 0, 0, ((Nat.shiftLeft 1 9383)), 0, 0, 0, ((Nat.shiftLeft 1 32200)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26085)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1765, 10, true, 1411⟩, ⟨(some 2), 899, 0, false, 899⟩, ⟨(some 3), 3660, 6, false, 756⟩, ⟨(some 7), 7112, 8, false, 6082⟩], 0x10000000000000004000000000200000000800000000000⟩, 0⟩,
  ⟨⟨2097, 0, []⟩, ⟨2097, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18783)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3661, 0, true, 2227⟩], 0x800000000000000⟩, 0⟩,
  ⟨⟨2103, 0, []⟩, ⟨2103, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 17988)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1763, 10, true, 933⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨2119, 0, []⟩, ⟨2119, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12943)), 0, 0], [⟨(some 3), 3607, 13, false, 31⟩], 0x80000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2120, 0, []⟩, ⟨2120, #v[((Nat.shiftLeft 1 12441)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28081)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13132)), 0, 0, ((Nat.shiftLeft 1 34194)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4883, 10, true, 2001⟩, ⟨(some 5), 22286, 10, false, 7862⟩], 0x20000000080000000000001000000000000020⟩, 0⟩,
  ⟨⟨2124, 0, []⟩, ⟨2124, #v[0, ((Nat.shiftLeft 1 11380)), 0, ((Nat.shiftLeft 1 9726)), ((Nat.shiftLeft 1 10681)), 0, ((Nat.shiftLeft 1 22948) ||| (Nat.shiftLeft 1 30415)), 0, ((Nat.shiftLeft 1 24575)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24575)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1737, 10, true, 1389⟩, ⟨(some 1), 17251, 12, true, 1385⟩, ⟨(some 8), 3333, 0, true, 1385⟩, ⟨(some 9), 32365, 3, true, 1389⟩], 0x80000000000000002000008080000480000100000⟩, 0⟩
]

private theorem mhnbReplayRows11_31_checked : mhnbReplayRows11_31.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_31_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_31 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_31_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
