module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_139 : List RawMixedReplayRow := [
  ⟨⟨14086, 0, []⟩, ⟨14086, #v[0, 0, ((Nat.shiftLeft 1 26260)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13541, 4, false, 1871⟩], 0x800000⟩, 0⟩,
  ⟨⟨14087, 0, []⟩, ⟨14087, #v[0, (decodePositions 5 0x79670e6fe1b80c2b0984f48), ((Nat.shiftLeft 1 18706) ||| (Nat.shiftLeft 1 29567)), 0, (decodePositions 6 0x3f7e071720e11c1a2a8338a84912), 0, (decodePositions 6 0x4dcb08a58113161b80c345504ad0), 0, 0, (decodePositions 6 0x44c587ce50d9cc17730104580ca8), 0, (decodePositions 5 0x7efc0f9ca1e59c38b906ce6), (decodePositions 9 0x898b100a61fbf03e5a079670dc061b3982b098390d), 0, 0, (decodePositions 10 0x44c587fee0fdf81f2d03c60871720dc0613d20104580bc8), 0, (decodePositions 5 0x9b960d9cc1a2a82b0984064), ((Nat.shiftLeft 1 18706) ||| (Nat.shiftLeft 1 29567)), 0, 0, (decodePositions 4 0x1372c2014c367304f48), 0, ((Nat.shiftLeft 1 8331) ||| (Nat.shiftLeft 1 14605) ||| (Nat.shiftLeft 1 22035))], [⟨(some 0), 13540, 4, true, 849⟩, ⟨(some 1), 9045, 11, true, 7889⟩, ⟨(some 4), 16240, 3, false, 11828⟩, ⟨(some 5), 14227, 4, true, 14132⟩, ⟨(some 8), 13836, 3, false, 2219⟩, ⟨(some 9), 22746, 5, true, 1231⟩], 0xc0011300000080a21000c0c00000626c80001130000008980040600080903000⟩, 0⟩,
  ⟨⟨14132, 0, []⟩, ⟨14132, #v[((Nat.shiftLeft 1 9304)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29512)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24546) ||| (Nat.shiftLeft 1 29512)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22592)), 0, 0, ((Nat.shiftLeft 1 24987) ||| (Nat.shiftLeft 1 28836)), 0], [⟨(some 1), 9068, 11, true, 7916⟩, ⟨(some 3), 37089, 1, false, 13727⟩, ⟨(some 6), 13727, 0, false, 13727⟩], 0x200000000080000000000000040000000000000000000000800000000000004⟩, 0⟩,
  ⟨⟨14226, 0, []⟩, ⟨14226, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7757)), ((Nat.shiftLeft 1 22678) ||| (Nat.shiftLeft 1 39991)), 0, 0, (decodePositions 4 0xc874185e02c4b04834), 0, ((Nat.shiftLeft 1 7757)), 0, 0, 0, (decodePositions 4 0x10f26162580f26807e6), 0, ((Nat.shiftLeft 1 7757))], [⟨(some 4), 15905, 3, false, 11708⟩, ⟨(some 5), 13773, 13, false, 11561⟩, ⟨(some 8), 14293, 3, true, 1366⟩, ⟨(some 9), 22626, 5, true, 1261⟩], 0x400003100000000010000088000000600400000000000000000000000000000000⟩, 0⟩,
  ⟨⟨15884, 0, []⟩, ⟨15884, #v[((Nat.shiftLeft 1 22079)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22079)), 0, 0, 0], [⟨(some 8), 26565, 3, false, 17733⟩], 0x2000000000000000000000000000000000000000000000000000000200⟩, 0⟩,
  ⟨⟨16148, 0, []⟩, ⟨16148, #v[0, ((Nat.shiftLeft 1 7143)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7143)), 0, 0, ((Nat.shiftLeft 1 7143)), ((Nat.shiftLeft 1 13067)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13067)), 0, 0, 0, 0], [⟨(some 2), 13979, 0, false, 13979⟩, ⟨(some 4), 37023, 8, false, 13979⟩, ⟨(some 8), 26162, 6, false, 308⟩, ⟨(some 9), 17346, 7, false, 308⟩], 0x8000000000000000000000000800040000000800000000000010000⟩, 0⟩,
  ⟨⟨16149, 0, []⟩, ⟨16149, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16956)), ((Nat.shiftLeft 1 16956)), 0, ((Nat.shiftLeft 1 16956)), 0, 0, ((Nat.shiftLeft 1 16956)), 0, 0, 0, 0], [⟨(some 3), 34849, 2, false, 15884⟩, ⟨(some 6), 15861, 5, false, 11660⟩], 0x1000000001000004008000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨16172, 0, []⟩, ⟨16172, #v[((Nat.shiftLeft 1 34363) ||| (Nat.shiftLeft 1 35770)), 0, ((Nat.shiftLeft 1 35744)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35744)), ((Nat.shiftLeft 1 14544)), 0, ((Nat.shiftLeft 1 21988)), 0, ((Nat.shiftLeft 1 30353)), 0, ((Nat.shiftLeft 1 34157)), 0, 0, 0, ((Nat.shiftLeft 1 21988) ||| (Nat.shiftLeft 1 35744))], [⟨(some 1), 332, 0, false, 332⟩, ⟨(some 2), 14039, 15, false, 6213⟩, ⟨(some 3), 34802, 15, true, 788⟩, ⟨(some 7), 16053, 2, true, 6785⟩], 0x208000000000100000200000800008008000000000000000000000000040000018⟩, 0⟩
]

private theorem mhnbReplayRows12_139_checked : mhnbReplayRows12_139.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_139_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_139 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_139_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
