module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_120 : List RawMixedReplayRow := [
  ⟨⟨7120, 0, []⟩, ⟨7120, #v[0, ((Nat.shiftLeft 1 1412)), 0, 0, 0, ((Nat.shiftLeft 1 19824)), 0, 0, 0, ((Nat.shiftLeft 1 1111)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14061) ||| (Nat.shiftLeft 1 19332) ||| (Nat.shiftLeft 1 22964)), 0, 0, ((Nat.shiftLeft 1 30040) ||| (Nat.shiftLeft 1 33819)), 0, ((Nat.shiftLeft 1 38790)), 0, ((Nat.shiftLeft 1 1111))], [⟨(some 0), 6823, 0, false, 6823⟩, ⟨(some 1), 11440, 11, false, 6928⟩, ⟨(some 8), 38557, 15, true, 8909⟩, ⟨(some 9), 7198, 5, false, 2007⟩], 0x4000010000000c0000060000000000000000001000000000000200000000100000⟩, 0⟩,
  ⟨⟨7121, 0, []⟩, ⟨7121, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10634)), ((Nat.shiftLeft 1 24213)), 0], [⟨(some 1), 11441, 11, false, 6929⟩], 0x10020000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7125, 0, []⟩, ⟨7125, #v[((Nat.shiftLeft 1 5485)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5485)), 0, ((Nat.shiftLeft 1 5485)), ((Nat.shiftLeft 1 5485)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5485)), ((Nat.shiftLeft 1 5485)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5485)), 0, ((Nat.shiftLeft 1 18895)), 0, 0], [⟨(some 4), 9867, 7, false, 6269⟩, ⟨(some 5), 2109, 10, false, 1433⟩], 0x100000400000000000008010000000000000200800002000000000000020⟩, 0⟩,
  ⟨⟨7135, 0, []⟩, ⟨7135, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30898)), ((Nat.shiftLeft 1 4195) ||| (Nat.shiftLeft 1 29838)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9813)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38825))], [⟨(some 0), 6808, 10, true, 5968⟩, ⟨(some 1), 11455, 11, false, 6799⟩, ⟨(some 3), 8703, 13, true, 3447⟩], 0x8000000000000000800000000000002004000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7137, 0, []⟩, ⟨7137, #v[0, ((Nat.shiftLeft 1 2517) ||| (Nat.shiftLeft 1 15205)), 0, 0, ((Nat.shiftLeft 1 2517)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20096)), 0, ((Nat.shiftLeft 1 15205) ||| (Nat.shiftLeft 1 39178))], [⟨(some 2), 5938, 5, false, 1281⟩, ⟨(some 4), 9908, 7, false, 7772⟩, ⟨(some 7), 27267, 14, false, 7888⟩], 0x210000800000000000000000000000000000000000000000000002000000014000⟩, 0⟩,
  ⟨⟨7140, 0, []⟩, ⟨7140, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 16536) ||| (Nat.shiftLeft 1 34477)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29301)), 0, ((Nat.shiftLeft 1 36518) ||| (Nat.shiftLeft 1 40101)), 0, 0, 0, ((Nat.shiftLeft 1 34477)), 0, ((Nat.shiftLeft 1 19990)), ((Nat.shiftLeft 1 2420) ||| (Nat.shiftLeft 1 15129)), 0, 0, ((Nat.shiftLeft 1 27154)), 0, 0], [⟨(some 8), 38536, 1, false, 1240⟩, ⟨(some 9), 7137, 0, false, 7137⟩], 0x1000000010010000040000000000400002000000000000020000000000000⟩, 0⟩,
  ⟨⟨7142, 0, []⟩, ⟨7142, #v[((Nat.shiftLeft 1 25410)), ((Nat.shiftLeft 1 2883) ||| (Nat.shiftLeft 1 7099)), (decodePositions 4 0x101ce1f7a8211302bdf), ((Nat.shiftLeft 1 24844) ||| (Nat.shiftLeft 1 35838) ||| (Nat.shiftLeft 1 35841)), 0, ((Nat.shiftLeft 1 21936) ||| (Nat.shiftLeft 1 24844)), 0, 0, ((Nat.shiftLeft 1 5838)), (decodePositions 6 0x4e190975209a7a12944238684226), 0, ((Nat.shiftLeft 1 7099) ||| (Nat.shiftLeft 1 36136)), 0, 0, ((Nat.shiftLeft 1 35838) ||| (Nat.shiftLeft 1 35841) ||| (Nat.shiftLeft 1 36855)), 0, ((Nat.shiftLeft 1 22365)), (decodePositions 4 0x11a501fde42e9a82757), ((Nat.shiftLeft 1 16756) ||| (Nat.shiftLeft 1 23861) ||| (Nat.shiftLeft 1 38738)), 0, ((Nat.shiftLeft 1 35841)), ((Nat.shiftLeft 1 18189) ||| (Nat.shiftLeft 1 32633)), 0, ((Nat.shiftLeft 1 16756) ||| (Nat.shiftLeft 1 18189) ||| (Nat.shiftLeft 1 38738))], [⟨(some 0), 6802, 0, false, 6802⟩, ⟨(some 1), 11462, 3, false, 6802⟩, ⟨(some 2), 5951, 0, false, 5951⟩, ⟨(some 4), 9903, 6, false, 6335⟩, ⟨(some 5), 2052, 0, false, 2052⟩, ⟨(some 7), 27276, 2, false, 12676⟩], 0x80000240020004802410000003000000240000940080000000500009408090020⟩, 0⟩,
  ⟨⟨7144, 0, []⟩, ⟨7144, #v[0, 0, ((Nat.shiftLeft 1 27708) ||| (Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 5521) ||| (Nat.shiftLeft 1 15352) ||| (Nat.shiftLeft 1 16683)), 0, ((Nat.shiftLeft 1 26930)), 0, 0, ((Nat.shiftLeft 1 7224) ||| (Nat.shiftLeft 1 35957) ||| (Nat.shiftLeft 1 36496)), 0, ((Nat.shiftLeft 1 5794)), ((Nat.shiftLeft 1 26930) ||| (Nat.shiftLeft 1 28885) ||| (Nat.shiftLeft 1 35957)), 0, 0, ((Nat.shiftLeft 1 13383) ||| (Nat.shiftLeft 1 26930)), 0, ((Nat.shiftLeft 1 26930) ||| (Nat.shiftLeft 1 35957)), 0, 0, 0, ((Nat.shiftLeft 1 13819) ||| (Nat.shiftLeft 1 23037) ||| (Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 9215) ||| (Nat.shiftLeft 1 15352))], [⟨(some 0), 6799, 0, false, 6799⟩, ⟨(some 1), 11464, 2, true, 5968⟩, ⟨(some 3), 8699, 7, false, 1965⟩, ⟨(some 6), 22240, 10, false, 7120⟩, ⟨(some 8), 38532, 1, false, 1228⟩, ⟨(some 9), 7135, 0, false, 7135⟩], 0x404000020000000020200080800000604020000420000010000000600001800000⟩, 0⟩
]

private theorem mhnbReplayRows12_120_checked : mhnbReplayRows12_120.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_120_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_120 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_120_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
