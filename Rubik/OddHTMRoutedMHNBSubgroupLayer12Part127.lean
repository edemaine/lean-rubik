module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_127 : List RawMixedReplayRow := [
  ⟨⟨7862, 0, []⟩, ⟨7862, #v[0, ((Nat.shiftLeft 1 7383) ||| (Nat.shiftLeft 1 14745)), ((Nat.shiftLeft 1 24318) ||| (Nat.shiftLeft 1 32682)), 0, 0, ((Nat.shiftLeft 1 38250)), 0, 0, 0, ((Nat.shiftLeft 1 4837) ||| (Nat.shiftLeft 1 18275) ||| (Nat.shiftLeft 1 35708)), ((Nat.shiftLeft 1 22223) ||| (Nat.shiftLeft 1 25076) ||| (Nat.shiftLeft 1 37984)), ((Nat.shiftLeft 1 30113)), 0, (decodePositions 4 0x1149a1ca5c28e58151b), 0, 0, 0, 0, ((Nat.shiftLeft 1 19488)), (decodePositions 4 0x12e7a255a8394802405), ((Nat.shiftLeft 1 29783) ||| (Nat.shiftLeft 1 37509)), 0, 0, 0], [⟨(some 0), 9682, 8, false, 7880⟩, ⟨(some 1), 12901, 4, false, 11732⟩, ⟨(some 8), 37697, 1, false, 1365⟩, ⟨(some 9), 6428, 0, false, 6428⟩], 0x20200c0080000000000003000008809010000000000100000080a02000⟩, 0⟩,
  ⟨⟨7865, 0, []⟩, ⟨7865, #v[0, 0, ((Nat.shiftLeft 1 5801) ||| (Nat.shiftLeft 1 7946) ||| (Nat.shiftLeft 1 28441)), ((Nat.shiftLeft 1 36209)), 0, 0, ((Nat.shiftLeft 1 22995)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37559)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9678, 8, false, 9270⟩, ⟨(some 1), 12903, 6, false, 5973⟩, ⟨(some 8), 37694, 1, false, 1347⟩], 0x800000000000000000000000100000040081800000⟩, 0⟩,
  ⟨⟨7867, 0, []⟩, ⟨7867, #v[0, 0, ((Nat.shiftLeft 1 20995)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6191) ||| (Nat.shiftLeft 1 20995)), 0, 0, 0, ((Nat.shiftLeft 1 37342)), 0, 0, ((Nat.shiftLeft 1 20995)), 0, 0, 0, 0, 0], [⟨(some 0), 9675, 11, true, 9661⟩, ⟨(some 1), 12893, 5, true, 7862⟩], 0x10000000080000000000c000000000000000000000001000000⟩, 0⟩,
  ⟨⟨7868, 0, []⟩, ⟨7868, #v[0, 0, ((Nat.shiftLeft 1 1530)), 0, ((Nat.shiftLeft 1 34687)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36170)), 0, 0, ((Nat.shiftLeft 1 39510)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1194) ||| (Nat.shiftLeft 1 37523)), 0, 0, 0], [⟨(some 0), 9672, 12, false, 1170⟩, ⟨(some 2), 7385, 7, true, 6929⟩, ⟨(some 3), 7266, 14, false, 356⟩, ⟨(some 4), 7737, 0, false, 7737⟩, ⟨(some 8), 37682, 1, false, 1346⟩], 0x2080000000000000400000020000000000000000000001000008000000⟩, 0⟩,
  ⟨⟨7871, 0, []⟩, ⟨7871, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33355)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33355)), ((Nat.shiftLeft 1 1065)), 0, 0, 0, 0, 0], [⟨(some 0), 9676, 11, true, 7860⟩, ⟨(some 8), 37685, 1, false, 1352⟩], 0x90000000000000200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7874, 0, []⟩, ⟨7874, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9153)), ((Nat.shiftLeft 1 28881)), 0, 0, ((Nat.shiftLeft 1 20630)), ((Nat.shiftLeft 1 913)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 913)), ((Nat.shiftLeft 1 8617)), ((Nat.shiftLeft 1 11615))], [⟨(some 1), 12929, 0, false, 12929⟩, ⟨(some 3), 7202, 13, false, 210⟩, ⟨(some 8), 37770, 3, true, 2614⟩, ⟨(some 9), 6473, 11, true, 6045⟩], 0x400010080000000000000002100000000801000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7880, 0, []⟩, ⟨7880, #v[0, 0, ((Nat.shiftLeft 1 19442)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36186)), 0, ((Nat.shiftLeft 1 19491)), 0, 0, 0, ((Nat.shiftLeft 1 30125)), 0, 0, 0, ((Nat.shiftLeft 1 17393)), 0, ((Nat.shiftLeft 1 19491)), ((Nat.shiftLeft 1 98)), 0], [⟨(some 2), 7427, 0, false, 7427⟩, ⟨(some 4), 7763, 7, false, 6351⟩, ⟨(some 6), 20834, 2, false, 1398⟩, ⟨(some 7), 28754, 4, false, 2614⟩, ⟨(some 8), 37765, 3, true, 2613⟩], 0x20100000100000000040000000000040000400000000000000000040000000⟩, 0⟩,
  ⟨⟨7889, 0, []⟩, ⟨7889, #v[0, 0, ((Nat.shiftLeft 1 3736) ||| (Nat.shiftLeft 1 32582)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30419)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7436, 0, false, 7436⟩, ⟨(some 7), 28768, 11, false, 7888⟩, ⟨(some 9), 6479, 9, false, 5927⟩], 0x200000000000000000000000102000000⟩, 0⟩
]

private theorem mhnbReplayRows12_127_checked : mhnbReplayRows12_127.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_127_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_127 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_127_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
