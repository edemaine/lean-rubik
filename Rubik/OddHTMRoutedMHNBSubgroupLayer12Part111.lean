module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_111 : List RawMixedReplayRow := [
  ⟨⟨6465, 0, []⟩, ⟨6465, #v[0, ((Nat.shiftLeft 1 24082)), ((Nat.shiftLeft 1 7089) ||| (Nat.shiftLeft 1 33053)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33053)), 0, 0], [⟨(some 1), 10689, 1, true, 1497⟩, ⟨(some 4), 6969, 11, true, 5793⟩, ⟨(some 5), 1365, 0, false, 1365⟩], 0x100000000000000000000000000000000000000000000000000018002000⟩, 0⟩,
  ⟨⟨6471, 0, []⟩, ⟨6471, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32870)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 26629, 1, false, 12574⟩], 0x200000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6617, 0, []⟩, ⟨6617, #v[0, 0, ((Nat.shiftLeft 1 24373)), 0, 0, 0, ((Nat.shiftLeft 1 24373)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24373))], [⟨(some 2), 5852, 0, false, 5852⟩, ⟨(some 4), 9980, 15, true, 1267⟩], 0x10000000000000000000000000000000000000000000000800000000002000000⟩, 0⟩,
  ⟨⟨6635, 0, []⟩, ⟨6635, #v[0, ((Nat.shiftLeft 1 3494) ||| (Nat.shiftLeft 1 17775)), ((Nat.shiftLeft 1 16872) ||| (Nat.shiftLeft 1 17775) ||| (Nat.shiftLeft 1 30401)), 0, (decodePositions 5 0x482208ade071f406d300852), 0, ((Nat.shiftLeft 1 18466) ||| (Nat.shiftLeft 1 36893)), 0, 0, ((Nat.shiftLeft 1 3494) ||| (Nat.shiftLeft 1 17775)), 0, (decodePositions 4 0x1304a115bc06d300be1), ((Nat.shiftLeft 1 3494) ||| (Nat.shiftLeft 1 17775) ||| (Nat.shiftLeft 1 30401)), 0, 0, (decodePositions 5 0x76c108ade077b4042900507), 0, ((Nat.shiftLeft 1 17775)), (decodePositions 5 0x76c108ade077b406d300852), 0, 0, 0, 0, (decodePositions 5 0x76c108ade077b405f080852)], [⟨(some 0), 6711, 0, false, 6711⟩, ⟨(some 1), 10955, 8, false, 6903⟩, ⟨(some 8), 38785, 12, true, 5429⟩, ⟨(some 9), 7043, 8, false, 6635⟩], 0xc000000000000180200080c00000004408000020000000180000600001002000⟩, 0⟩,
  ⟨⟨6639, 0, []⟩, ⟨6639, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10353)), 0, 0, ((Nat.shiftLeft 1 10353)), 0, ((Nat.shiftLeft 1 10353)), 0, 0, 0, ((Nat.shiftLeft 1 10353)), 0, ((Nat.shiftLeft 1 10353))], [⟨(some 0), 6707, 11, true, 6635⟩], 0x4000010000000000100000400000002000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6640, 0, []⟩, ⟨6640, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 7813) ||| (Nat.shiftLeft 1 36473)), ((Nat.shiftLeft 1 19717)), 0, ((Nat.shiftLeft 1 3073)), ((Nat.shiftLeft 1 7414) ||| (Nat.shiftLeft 1 14197)), ((Nat.shiftLeft 1 25405)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7813) ||| (Nat.shiftLeft 1 28643)), 0, 0, 0, ((Nat.shiftLeft 1 38584)), ((Nat.shiftLeft 1 14197)), ((Nat.shiftLeft 1 28734)), 0, ((Nat.shiftLeft 1 35749))], [⟨(some 0), 6703, 3, false, 5271⟩, ⟨(some 2), 5806, 5, true, 1147⟩, ⟨(some 3), 9147, 5, false, 6877⟩, ⟨(some 6), 21977, 10, false, 6904⟩, ⟨(some 7), 26825, 7, true, 6785⟩, ⟨(some 9), 7048, 0, false, 7048⟩], 0x10000040800200000000080000000000000000010802000000140800000000000⟩, 0⟩,
  ⟨⟨6641, 0, []⟩, ⟨6641, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12832)), 0, 0, 0, 0, 0, 0], [⟨(some 6), 21976, 4, true, 5848⟩], 0x4000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6645, 0, []⟩, ⟨6645, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12115)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35745)), 0, ((Nat.shiftLeft 1 2329)), 0, 0, 0, ((Nat.shiftLeft 1 12115)), 0, ((Nat.shiftLeft 1 12115))], [⟨(some 0), 6697, 3, false, 231⟩, ⟨(some 8), 38793, 14, false, 7115⟩], 0x400001000000000010000000400000000000001000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_111_checked : mhnbReplayRows12_111.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_111_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_111 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_111_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
