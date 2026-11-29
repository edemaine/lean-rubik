module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_106 : List RawMixedReplayRow := [
  ⟨⟨6299, 0, []⟩, ⟨6299, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29763)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35415)), 0, 0, 0], [⟨(some 1), 10624, 2, true, 851⟩, ⟨(some 9), 7499, 11, true, 6947⟩], 0x40000000000000000000000001000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6301, 0, []⟩, ⟨6301, #v[0, ((Nat.shiftLeft 1 15872) ||| (Nat.shiftLeft 1 18636) ||| (Nat.shiftLeft 1 35828)), (decodePositions 4 0x11c0222fd01a8b016fd), 0, ((Nat.shiftLeft 1 13590)), 0, ((Nat.shiftLeft 1 13590) ||| (Nat.shiftLeft 1 40276)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 924) ||| (Nat.shiftLeft 1 959) ||| (Nat.shiftLeft 1 6585)), 0, ((Nat.shiftLeft 1 6556)), 0, ((Nat.shiftLeft 1 13590)), (decodePositions 4 0x33720667001df8039c), 0, ((Nat.shiftLeft 1 13590) ||| (Nat.shiftLeft 1 40143)), ((Nat.shiftLeft 1 929)), ((Nat.shiftLeft 1 13590))], [⟨(some 3), 9548, 4, false, 8156⟩, ⟨(some 6), 21391, 7, false, 8156⟩, ⟨(some 8), 36498, 1, true, 1194⟩], 0x100800400000202000001000020000000000000000000002000008000004008000⟩, 0⟩,
  ⟨⟨6303, 0, []⟩, ⟨6303, #v[((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, 0, ((Nat.shiftLeft 1 31241)), 0, ((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, 0, ((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, ((Nat.shiftLeft 1 31241)), 0, 0, ((Nat.shiftLeft 1 36409)), ((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, ((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, 0, ((Nat.shiftLeft 1 12848) ||| (Nat.shiftLeft 1 36409)), ((Nat.shiftLeft 1 31241) ||| (Nat.shiftLeft 1 36409)), 0, ((Nat.shiftLeft 1 22665) ||| (Nat.shiftLeft 1 31241)), 0], [⟨(some 0), 6203, 0, false, 6203⟩, ⟨(some 1), 10615, 2, true, 1195⟩, ⟨(some 8), 36502, 1, true, 1195⟩, ⟨(some 9), 7503, 6, false, 6203⟩], 0x1008000064080000000600001802000000008000060000000300000400000006⟩, 0⟩,
  ⟨⟨6305, 0, []⟩, ⟨6305, #v[((Nat.shiftLeft 1 37705)), 0, ((Nat.shiftLeft 1 25282) ||| (Nat.shiftLeft 1 27116)), 0, 0, 0, ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 34292)), 0, 0, 0, ((Nat.shiftLeft 1 26002)), 0, ((Nat.shiftLeft 1 27116)), ((Nat.shiftLeft 1 37705)), ((Nat.shiftLeft 1 9321) ||| (Nat.shiftLeft 1 29697) ||| (Nat.shiftLeft 1 37705)), ((Nat.shiftLeft 1 356)), ((Nat.shiftLeft 1 30019) ||| (Nat.shiftLeft 1 37730) ||| (Nat.shiftLeft 1 39340)), 0, 0, 0, ((Nat.shiftLeft 1 1718)), 0, ((Nat.shiftLeft 1 537)), 0], [⟨(some 1), 10618, 2, true, 1147⟩, ⟨(some 2), 9301, 14, false, 7436⟩, ⟨(some 4), 6537, 13, true, 2015⟩, ⟨(some 5), 1276, 4, true, 184⟩, ⟨(some 7), 26440, 7, false, 7888⟩, ⟨(some 8), 36500, 1, true, 1316⟩, ⟨(some 9), 7505, 11, true, 7173⟩], 0x10004000000000030480102004020000080000000001000000000088000200⟩, 0⟩,
  ⟨⟨6307, 0, []⟩, ⟨6307, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2982)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 6195, 4, false, 3407⟩], 0x100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6308, 0, []⟩, ⟨6308, #v[0, ((Nat.shiftLeft 1 10430)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29785)), 0, ((Nat.shiftLeft 1 17970)), ((Nat.shiftLeft 1 19325)), 0, 0, 0, 0, 0], [⟨(some 0), 6192, 9, true, 2523⟩, ⟨(some 1), 10626, 2, false, 781⟩, ⟨(some 9), 7508, 11, true, 7172⟩], 0x100100000800000000000000000000000000000000000200000⟩, 0⟩,
  ⟨⟨6309, 0, []⟩, ⟨6309, #v[(decodePositions 4 0x100001667014e48085f), 0, 0, ((Nat.shiftLeft 1 26890)), 0, ((Nat.shiftLeft 1 30574)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9857)), 0, ((Nat.shiftLeft 1 26890)), ((Nat.shiftLeft 1 5040)), 0, ((Nat.shiftLeft 1 22940)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6193, 8, false, 2384⟩, ⟨(some 1), 10627, 2, false, 759⟩, ⟨(some 8), 36496, 1, true, 1408⟩, ⟨(some 9), 7509, 6, false, 6083⟩], 0x20000080100000008000000000000010000040000000602⟩, 0⟩,
  ⟨⟨6335, 0, []⟩, ⟨6335, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33558)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12159)), 0, 0, ((Nat.shiftLeft 1 37533))], [⟨(some 1), 10583, 1, true, 1487⟩, ⟨(some 8), 36591, 8, true, 7007⟩], 0x400000000040000000000000000000000000000000000080000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_106_checked : mhnbReplayRows12_106.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_106_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_106 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_106_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
