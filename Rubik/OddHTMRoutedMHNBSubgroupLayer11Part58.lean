module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_58 : List RawMixedReplayRow := [
  ⟨⟨6877, 0, []⟩, ⟨6877, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21249)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15628)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11197, 11, false, 6869⟩, ⟨(some 5), 1621, 0, true, 1147⟩], 0x1000000000000000000800000000000000000000⟩, 0⟩,
  ⟨⟨6880, 0, []⟩, ⟨6880, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5665)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22975)), 0], [⟨(some 9), 6898, 5, false, 1287⟩], 0x1000000000000000000000000200000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6884, 0, []⟩, ⟨6884, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22074)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 7056, 3, false, 470⟩], 0x400000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6885, 0, []⟩, ⟨6885, #v[((Nat.shiftLeft 1 20022)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15115)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7061)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20022)), 0], [⟨(some 0), 7057, 8, false, 323⟩, ⟨(some 1), 11205, 11, false, 6885⟩], 0x10000000000000000000000000000008000000000000080000000000000004⟩, 0⟩,
  ⟨⟨6903, 0, []⟩, ⟨6903, #v[((Nat.shiftLeft 1 26847)), 0, 0, ((Nat.shiftLeft 1 1829) ||| (Nat.shiftLeft 1 3972) ||| (Nat.shiftLeft 1 19688)), 0, (decodePositions 4 0x9f50133a007c200725), 0, ((Nat.shiftLeft 1 3972) ||| (Nat.shiftLeft 1 19688)), ((Nat.shiftLeft 1 1829) ||| (Nat.shiftLeft 1 19688) ||| (Nat.shiftLeft 1 20392)), 0, ((Nat.shiftLeft 1 3972) ||| (Nat.shiftLeft 1 19688)), 0, 0, ((Nat.shiftLeft 1 17185) ||| (Nat.shiftLeft 1 19688) ||| (Nat.shiftLeft 1 20392)), ((Nat.shiftLeft 1 1829) ||| (Nat.shiftLeft 1 19688) ||| (Nat.shiftLeft 1 20392)), 0, ((Nat.shiftLeft 1 19688)), 0, 0, ((Nat.shiftLeft 1 3972) ||| (Nat.shiftLeft 1 19688) ||| (Nat.shiftLeft 1 20392)), 0, 0, ((Nat.shiftLeft 1 3972) ||| (Nat.shiftLeft 1 19688)), 0], [⟨(some 2), 6214, 0, false, 6214⟩, ⟨(some 4), 9726, 14, true, 1242⟩, ⟨(some 5), 1573, 0, true, 859⟩, ⟨(some 7), 26917, 9, true, 7142⟩], 0x8000000250000000200000809000000042000048010000240000c000000008⟩, 0⟩,
  ⟨⟨6904, 0, []⟩, ⟨6904, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18557) ||| (Nat.shiftLeft 1 31782)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31782)), 0, 0, 0], [⟨(some 0), 7039, 8, false, 5195⟩], 0x20000000000000000800000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6909, 0, []⟩, ⟨6909, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30707)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6887, 5, true, 6155⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6923, 0, []⟩, ⟨6923, #v[0, ((Nat.shiftLeft 1 22469)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35375)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27672) ||| (Nat.shiftLeft 1 39451)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30866)), 0, 0], [⟨(some 0), 7023, 14, true, 6281⟩, ⟨(some 3), 9019, 1, true, 3766⟩, ⟨(some 5), 1649, 0, true, 1005⟩, ⟨(some 6), 21916, 10, false, 5800⟩], 0x400000000000000000000000012000000000000800000000000000008000⟩, 0⟩
]

private theorem mhnbReplayRows11_58_checked : mhnbReplayRows11_58.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_58_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_58 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_58_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
