module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_99 : List RawMixedReplayRow := [
  ⟨⟨6088, 0, []⟩, ⟨6088, #v[0, ((Nat.shiftLeft 1 20901)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20901)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6415, 0, false, 6415⟩], 0x4000000000000000000000000001000⟩, 0⟩,
  ⟨⟨6089, 0, []⟩, ⟨6089, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27922)), 0, 0, ((Nat.shiftLeft 1 24056)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26152))], [⟨(some 0), 6414, 5, true, 2347⟩, ⟨(some 1), 10397, 11, false, 2101⟩], 0x4000000000000000000000000000004000000020000000000000000000000000⟩, 0⟩,
  ⟨⟨6092, 0, []⟩, ⟨6092, #v[0, ((Nat.shiftLeft 1 8047)), ((Nat.shiftLeft 1 26147)), 0, ((Nat.shiftLeft 1 6793) ||| (Nat.shiftLeft 1 26147)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26147)), 0, ((Nat.shiftLeft 1 26147)), ((Nat.shiftLeft 1 14022)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20775))], [⟨(some 1), 10415, 11, false, 2097⟩, ⟨(some 2), 8999, 0, false, 8999⟩, ⟨(some 4), 6761, 0, false, 6761⟩, ⟨(some 5), 1172, 0, false, 1172⟩], 0x80000000000000200200000800000000000000000000000000004400001010000⟩, 0⟩,
  ⟨⟨6093, 0, []⟩, ⟨6093, #v[0, ((Nat.shiftLeft 1 39619)), ((Nat.shiftLeft 1 17614)), 0, 0, 0, ((Nat.shiftLeft 1 14595)), 0, ((Nat.shiftLeft 1 12708)), 0, 0, ((Nat.shiftLeft 1 14595)), 0, 0, ((Nat.shiftLeft 1 250)), ((Nat.shiftLeft 1 32758)), 0, ((Nat.shiftLeft 1 17708)), 0, ((Nat.shiftLeft 1 17454)), 0, 0, 0, ((Nat.shiftLeft 1 32368))], [⟨(some 0), 6409, 4, true, 1268⟩, ⟨(some 1), 10414, 11, false, 2096⟩, ⟨(some 6), 20972, 4, true, 9306⟩, ⟨(some 8), 36313, 12, true, 2588⟩], 0x4000000004000000200000401000000004000000800000080000000000802000⟩, 0⟩,
  ⟨⟨6094, 0, []⟩, ⟨6094, #v[0, 0, ((Nat.shiftLeft 1 3332) ||| (Nat.shiftLeft 1 8377) ||| (Nat.shiftLeft 1 37626)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8377)), 0, 0, ((Nat.shiftLeft 1 27736)), 0, 0], [⟨(some 8), 36317, 6, false, 7868⟩, ⟨(some 9), 7245, 13, false, 929⟩], 0x2000000008000000000000000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨6101, 0, []⟩, ⟨6101, #v[0, ((Nat.shiftLeft 1 4539)), ((Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 25317)), ((Nat.shiftLeft 1 25157)), ((Nat.shiftLeft 1 13617) ||| (Nat.shiftLeft 1 18890) ||| (Nat.shiftLeft 1 34005)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 37131) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 4539) ||| (Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 40127)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 37131) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 24833)), 0, ((Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 18890) ||| (Nat.shiftLeft 1 25317)), (decodePositions 4 0xef7e1840424e503769), ((Nat.shiftLeft 1 25082) ||| (Nat.shiftLeft 1 37131) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 25317)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 37131) ||| (Nat.shiftLeft 1 39581)), (decodePositions 5 0x61010c14c127281bb481cd3), ((Nat.shiftLeft 1 13617) ||| (Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 25317)), 0, 0, ((Nat.shiftLeft 1 7379) ||| (Nat.shiftLeft 1 14185)), ((Nat.shiftLeft 1 25157) ||| (Nat.shiftLeft 1 37131) ||| (Nat.shiftLeft 1 39581)), ((Nat.shiftLeft 1 14185) ||| (Nat.shiftLeft 1 15682))], [⟨(some 3), 9644, 10, true, 6301⟩, ⟨(some 4), 6809, 10, true, 6453⟩, ⟨(some 5), 1181, 10, true, 359⟩, ⟨(some 6), 20987, 4, true, 6301⟩, ⟨(some 8), 36283, 12, true, 1895⟩, ⟨(some 9), 7313, 7, true, 1895⟩], 0x8202824000000180208030c0028018410c20002000c01a12002829010180008000⟩, 0⟩,
  ⟨⟨6103, 0, []⟩, ⟨6103, #v[((Nat.shiftLeft 1 10773) ||| (Nat.shiftLeft 1 17901)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10773)), 0, ((Nat.shiftLeft 1 30848)), ((Nat.shiftLeft 1 24118)), 0, ((Nat.shiftLeft 1 17901)), 0, 0, ((Nat.shiftLeft 1 10773) ||| (Nat.shiftLeft 1 34463)), ((Nat.shiftLeft 1 10773) ||| (Nat.shiftLeft 1 30848)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17901) ||| (Nat.shiftLeft 1 28507)), 0, ((Nat.shiftLeft 1 10773)), 0], [⟨(some 0), 6400, 0, false, 6400⟩, ⟨(some 1), 10427, 2, false, 953⟩, ⟨(some 4), 6801, 0, false, 6801⟩, ⟨(some 5), 1183, 0, false, 1183⟩], 0x8000240000000000000001821000000010000200080000100000000000006⟩, 0⟩,
  ⟨⟨6105, 0, []⟩, ⟨6105, #v[((Nat.shiftLeft 1 2122)), ((Nat.shiftLeft 1 3111) ||| (Nat.shiftLeft 1 24891) ||| (Nat.shiftLeft 1 32672)), (decodePositions 5 0x995f0e9aa19a5c090b80c27), 0, ((Nat.shiftLeft 1 26263)), 0, ((Nat.shiftLeft 1 3111)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7611)), 0, ((Nat.shiftLeft 1 13339) ||| (Nat.shiftLeft 1 18462) ||| (Nat.shiftLeft 1 38860)), 0, ((Nat.shiftLeft 1 28315) ||| (Nat.shiftLeft 1 39263)), ((Nat.shiftLeft 1 18889) ||| (Nat.shiftLeft 1 22559)), ((Nat.shiftLeft 1 3111) ||| (Nat.shiftLeft 1 6907) ||| (Nat.shiftLeft 1 38584)), ((Nat.shiftLeft 1 12504) ||| (Nat.shiftLeft 1 17486) ||| (Nat.shiftLeft 1 24891)), 0, ((Nat.shiftLeft 1 28084)), ((Nat.shiftLeft 1 26263) ||| (Nat.shiftLeft 1 32669) ||| (Nat.shiftLeft 1 32672)), ((Nat.shiftLeft 1 18462) ||| (Nat.shiftLeft 1 29405) ||| (Nat.shiftLeft 1 35076)), ((Nat.shiftLeft 1 24874) ||| (Nat.shiftLeft 1 27443))], [⟨(some 0), 6396, 3, false, 1894⟩, ⟨(some 1), 10424, 11, false, 1990⟩, ⟨(some 2), 8891, 15, true, 2025⟩, ⟨(some 7), 26379, 8, false, 1389⟩, ⟨(some 8), 36266, 15, false, 13986⟩, ⟨(some 9), 7303, 7, false, 2743⟩], 0x2108100300200042a06006014000030002000000000000040000002000c1806008⟩, 0⟩
]

private theorem mhnbReplayRows12_99_checked : mhnbReplayRows12_99.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_99_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_99 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_99_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
