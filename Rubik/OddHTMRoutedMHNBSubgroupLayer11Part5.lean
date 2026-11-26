module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_5 : List RawMixedReplayRow := [
  ⟨⟨217, 0, []⟩, ⟨217, #v[((Nat.shiftLeft 1 15179) ||| (Nat.shiftLeft 1 16670)), 0, 0, ((Nat.shiftLeft 1 1992)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8427)), 0, ((Nat.shiftLeft 1 39508)), 0, 0, ((Nat.shiftLeft 1 8427)), 0, 0, 0, ((Nat.shiftLeft 1 8427)), 0, 0], [⟨(some 0), 165, 0, false, 165⟩, ⟨(some 1), 16057, 3, false, 165⟩, ⟨(some 9), 30475, 2, false, 165⟩], 0x2000000000020000000000800400000000000000000000000000800000006⟩, 0⟩,
  ⟨⟨225, 0, []⟩, ⟨225, #v[0, 0, 0, ((Nat.shiftLeft 1 33936)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 22539, 15, false, 7015⟩], 0x8000000000⟩, 0⟩,
  ⟨⟨231, 0, []⟩, ⟨231, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2499)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23557)), 0, 0, 0, 0, 0], [⟨(some 0), 155, 0, false, 155⟩, ⟨(some 9), 30472, 2, true, 2002⟩], 0x10000000000000001000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨288, 0, []⟩, ⟨288, #v[0, 0, ((Nat.shiftLeft 1 20590) ||| (Nat.shiftLeft 1 32354)), 0, 0, 0, ((Nat.shiftLeft 1 32354)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20590)), 0, 0, 0, ((Nat.shiftLeft 1 20590) ||| (Nat.shiftLeft 1 32354)), 0, 0, ((Nat.shiftLeft 1 20590)), 0, 0, ((Nat.shiftLeft 1 32354)), 0, 0], [⟨(some 0), 692, 0, true, 308⟩], 0x10000000080000000400000000004000000000000080000000000800000⟩, 0⟩,
  ⟨⟨289, 0, []⟩, ⟨289, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13900)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 693, 0, true, 305⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨297, 0, []⟩, ⟨297, #v[0, ((Nat.shiftLeft 1 26630) ||| (Nat.shiftLeft 1 29990)), ((Nat.shiftLeft 1 29990)), 0, ((Nat.shiftLeft 1 29990)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29990)), 0, ((Nat.shiftLeft 1 26630) ||| (Nat.shiftLeft 1 29990)), ((Nat.shiftLeft 1 26630) ||| (Nat.shiftLeft 1 29990)), 0, 0, ((Nat.shiftLeft 1 26630)), 0, ((Nat.shiftLeft 1 29990)), ((Nat.shiftLeft 1 26630)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29990))], [⟨(some 4), 310, 11, false, 296⟩, ⟨(some 5), 22707, 9, true, 6235⟩], 0x40000000000000801000008000000020040000200000000000002000010030000⟩, 0⟩,
  ⟨⟨298, 0, []⟩, ⟨298, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19555)), 0, 0, 0, 0, 0], [⟨(some 9), 30298, 7, false, 766⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨299, 0, []⟩, ⟨299, #v[((Nat.shiftLeft 1 2243)), ((Nat.shiftLeft 1 22613) ||| (Nat.shiftLeft 1 34636)), 0, 0, ((Nat.shiftLeft 1 5923)), 0, 0, ((Nat.shiftLeft 1 2243)), ((Nat.shiftLeft 1 10918)), (decodePositions 4 0xdc4e127700b9181049), 0, ((Nat.shiftLeft 1 34636)), ((Nat.shiftLeft 1 23275) ||| (Nat.shiftLeft 1 39683)), ((Nat.shiftLeft 1 13518) ||| (Nat.shiftLeft 1 20731)), 0, ((Nat.shiftLeft 1 18331) ||| (Nat.shiftLeft 1 19063)), ((Nat.shiftLeft 1 21947)), ((Nat.shiftLeft 1 34636)), ((Nat.shiftLeft 1 19063) ||| (Nat.shiftLeft 1 34636)), 0, ((Nat.shiftLeft 1 2243)), ((Nat.shiftLeft 1 8189)), ((Nat.shiftLeft 1 2243) ||| (Nat.shiftLeft 1 33884) ||| (Nat.shiftLeft 1 36043)), 0], [⟨(some 0), 687, 11, true, 471⟩, ⟨(some 1), 16139, 10, true, 6117⟩, ⟨(some 2), 288, 0, false, 288⟩, ⟨(some 3), 303, 11, false, 299⟩, ⟨(some 4), 308, 0, false, 308⟩, ⟨(some 5), 22709, 0, true, 6987⟩, ⟨(some 6), 27659, 5, true, 7169⟩, ⟨(some 7), 8309, 2, false, 6955⟩, ⟨(some 8), 4571, 10, true, 946⟩, ⟨(some 9), 30299, 2, true, 1138⟩], 0x1800200800000080100200c00002010004001810088000000000200000011400⟩, 0⟩
]

private theorem mhnbReplayRows11_5_checked : mhnbReplayRows11_5.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_5_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_5 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
