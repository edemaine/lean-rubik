module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_11 : List RawMixedReplayRow := [
  ⟨⟨308, 0, []⟩, ⟨308, #v[((Nat.shiftLeft 1 7260)), (decodePositions 5 0x91220f542186702fed01de1), ((Nat.shiftLeft 1 20766) ||| (Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 25720)), ((Nat.shiftLeft 1 25092) ||| (Nat.shiftLeft 1 34229)), ((Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 33624)), 0, ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 20766) ||| (Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 14948) ||| (Nat.shiftLeft 1 37762)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 20766) ||| (Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 20766) ||| (Nat.shiftLeft 1 31393)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 7260)), ((Nat.shiftLeft 1 31393)), 0, ((Nat.shiftLeft 1 31393))], [⟨(some 0), 672, 0, false, 672⟩, ⟨(some 1), 16148, 0, false, 16148⟩, ⟨(some 2), 299, 0, false, 299⟩, ⟨(some 3), 288, 0, false, 288⟩, ⟨(some 4), 303, 11, false, 299⟩, ⟨(some 7), 8325, 11, true, 7169⟩, ⟨(some 8), 4580, 10, true, 1386⟩], 0x200000080040080600400402001080100030010002000080401000200804084004⟩, 0⟩,
  ⟨⟨309, 0, []⟩, ⟨309, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38138)), 0, 0, ((Nat.shiftLeft 1 38138)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37093)), 0, 0, ((Nat.shiftLeft 1 11472) ||| (Nat.shiftLeft 1 24670)), ((Nat.shiftLeft 1 24670) ||| (Nat.shiftLeft 1 31675) ||| (Nat.shiftLeft 1 38074)), ((Nat.shiftLeft 1 38138)), 0, 0, 0, 0], [⟨(some 0), 673, 4, false, 193⟩, ⟨(some 1), 16149, 0, false, 16149⟩, ⟨(some 2), 298, 0, false, 298⟩, ⟨(some 4), 302, 11, false, 298⟩, ⟨(some 5), 22724, 6, false, 6823⟩, ⟨(some 7), 8324, 14, false, 6823⟩], 0x105100300000010000000000000000200000008000000000000000⟩, 0⟩,
  ⟨⟨317, 0, []⟩, ⟨317, #v[((Nat.shiftLeft 1 19591) ||| (Nat.shiftLeft 1 20805)), ((Nat.shiftLeft 1 14673)), ((Nat.shiftLeft 1 14673)), (decodePositions 4 0xa28a135f826438253d), ((Nat.shiftLeft 1 39035)), ((Nat.shiftLeft 1 19591)), 0, (decodePositions 4 0xa28a135f826438253d), ((Nat.shiftLeft 1 20805) ||| (Nat.shiftLeft 1 33618)), ((Nat.shiftLeft 1 2575) ||| (Nat.shiftLeft 1 17174)), ((Nat.shiftLeft 1 19591) ||| (Nat.shiftLeft 1 20805)), 0, ((Nat.shiftLeft 1 30805)), ((Nat.shiftLeft 1 9533) ||| (Nat.shiftLeft 1 19591) ||| (Nat.shiftLeft 1 19838)), 0, 0, (decodePositions 4 0xa28a135f826438253d), 0, ((Nat.shiftLeft 1 8497)), ((Nat.shiftLeft 1 19591) ||| (Nat.shiftLeft 1 20805)), ((Nat.shiftLeft 1 19591) ||| (Nat.shiftLeft 1 19838) ||| (Nat.shiftLeft 1 20805)), ((Nat.shiftLeft 1 8497) ||| (Nat.shiftLeft 1 20839) ||| (Nat.shiftLeft 1 39035)), ((Nat.shiftLeft 1 19838)), ((Nat.shiftLeft 1 35060))], [⟨(some 2), 353, 11, true, 333⟩, ⟨(some 3), 263, 11, true, 47⟩, ⟨(some 4), 266, 0, true, 146⟩, ⟨(some 5), 22763, 10, false, 6155⟩, ⟨(some 6), 27677, 15, true, 6812⟩, ⟨(some 7), 8363, 11, true, 7019⟩, ⟨(some 8), 4636, 10, true, 802⟩, ⟨(some 9), 30317, 7, true, 970⟩], 0x200021a00882200800001800000084008000220140182200000400803100200088⟩, 0⟩,
  ⟨⟨318, 0, []⟩, ⟨318, #v[0, ((Nat.shiftLeft 1 33295)), 0, 0, 0, ((Nat.shiftLeft 1 6666)), ((Nat.shiftLeft 1 25103)), 0, 0, ((Nat.shiftLeft 1 33295)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33295)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 344, 0, false, 344⟩, ⟨(some 3), 250, 11, false, 62⟩, ⟨(some 6), 27678, 6, false, 2595⟩], 0x2000000000000000080000002000400000000040000⟩, 0⟩,
  ⟨⟨320, 0, []⟩, ⟨320, #v[0, ((Nat.shiftLeft 1 15701)), ((Nat.shiftLeft 1 14092)), 0, (decodePositions 4 0xef261bb5033cb83cc5), 0, ((Nat.shiftLeft 1 30611)), 0, 0, ((Nat.shiftLeft 1 20731) ||| (Nat.shiftLeft 1 28112) ||| (Nat.shiftLeft 1 32820)), 0, 0, 0, ((Nat.shiftLeft 1 19834)), 0, ((Nat.shiftLeft 1 15701) ||| (Nat.shiftLeft 1 20611) ||| (Nat.shiftLeft 1 23483)), 0, ((Nat.shiftLeft 1 20731)), ((Nat.shiftLeft 1 1089) ||| (Nat.shiftLeft 1 20731) ||| (Nat.shiftLeft 1 31923)), 0, 0, ((Nat.shiftLeft 1 28372) ||| (Nat.shiftLeft 1 30611)), ((Nat.shiftLeft 1 25685)), 0], [⟨(some 0), 661, 11, false, 317⟩, ⟨(some 1), 16160, 9, true, 2349⟩, ⟨(some 8), 4644, 12, true, 763⟩, ⟨(some 9), 30320, 11, true, 970⟩], 0x80100000180a0000000400001000000002020000000080000600100001000⟩, 0⟩,
  ⟨⟨322, 0, []⟩, ⟨322, #v[0, ((Nat.shiftLeft 1 34994)), 0, 0, ((Nat.shiftLeft 1 3269) ||| (Nat.shiftLeft 1 14485)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12419)), 0, ((Nat.shiftLeft 1 35144)), 0, ((Nat.shiftLeft 1 13022)), 0, ((Nat.shiftLeft 1 21664))], [⟨(some 0), 662, 11, false, 322⟩, ⟨(some 1), 16162, 8, false, 6788⟩, ⟨(some 4), 273, 11, false, 191⟩, ⟨(some 8), 4649, 10, true, 1401⟩, ⟨(some 9), 30322, 13, false, 963⟩], 0x4000020000400010000000000000000000000000000000000040200000200000⟩, 0⟩,
  ⟨⟨323, 0, []⟩, ⟨323, #v[0, 0, ((Nat.shiftLeft 1 8311)), ((Nat.shiftLeft 1 3649)), 0, ((Nat.shiftLeft 1 36125)), 0, 0, ((Nat.shiftLeft 1 148)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 663, 11, false, 323⟩, ⟨(some 4), 272, 11, false, 190⟩, ⟨(some 8), 4648, 10, true, 922⟩, ⟨(some 9), 30323, 13, false, 975⟩], 0x20000020000040008000000⟩, 0⟩,
  ⟨⟨325, 0, []⟩, ⟨325, #v[((Nat.shiftLeft 1 34558)), ((Nat.shiftLeft 1 106) ||| (Nat.shiftLeft 1 29757)), 0, ((Nat.shiftLeft 1 34558)), ((Nat.shiftLeft 1 18186) ||| (Nat.shiftLeft 1 34527) ||| (Nat.shiftLeft 1 39937)), 0, ((Nat.shiftLeft 1 30036)), 0, ((Nat.shiftLeft 1 34558)), 0, 0, ((Nat.shiftLeft 1 106)), 0, 0, 0, (decodePositions 4 0x12f6c231583aaa01127), ((Nat.shiftLeft 1 34558)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34558)), ((Nat.shiftLeft 1 106) ||| (Nat.shiftLeft 1 34527))], [⟨(some 2), 337, 12, true, 210⟩, ⟨(some 4), 282, 11, false, 170⟩, ⟨(some 5), 22767, 5, false, 7679⟩, ⟨(some 7), 8367, 11, true, 6927⟩], 0x210080000000000000002001000000000200000000400000200004804000014020⟩, 0⟩
]

private theorem mhnbReplayRows12_11_checked : mhnbReplayRows12_11.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_11_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_11 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
