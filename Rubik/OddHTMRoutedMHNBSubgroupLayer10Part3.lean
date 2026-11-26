module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_3 : List RawMixedReplayRow := [
  ⟨⟨1043, 0, []⟩, ⟨1043, #v[0, ((Nat.shiftLeft 1 6462) ||| (Nat.shiftLeft 1 7365)), 0, ((Nat.shiftLeft 1 29642)), ((Nat.shiftLeft 1 32961)), 0, 0, 0, ((Nat.shiftLeft 1 27344)), 0, ((Nat.shiftLeft 1 27386) ||| (Nat.shiftLeft 1 32722)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34673)), ((Nat.shiftLeft 1 32961)), 0, ((Nat.shiftLeft 1 1745)), ((Nat.shiftLeft 1 27386)), 0, ((Nat.shiftLeft 1 27386)), 0], [⟨(some 0), 1383, 0, false, 1383⟩, ⟨(some 8), 1047, 10, true, 1043⟩, ⟨(some 9), 32483, 7, true, 1043⟩], 0x8000020040020000200000000000000808002000000000040040000001000⟩, 0⟩,
  ⟨⟨1050, 0, []⟩, ⟨1050, #v[0, 0, 0, ((Nat.shiftLeft 1 4576) ||| (Nat.shiftLeft 1 28272)), ((Nat.shiftLeft 1 9413) ||| (Nat.shiftLeft 1 35696) ||| (Nat.shiftLeft 1 37197)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9624) ||| (Nat.shiftLeft 1 25288)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20250) ||| (Nat.shiftLeft 1 29635)), 0, ((Nat.shiftLeft 1 15161))], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩, ⟨(some 8), 1034, 0, false, 1034⟩, ⟨(some 9), 32490, 3, false, 1034⟩], 0x40030000000000000000001800000000000000000000000000006c0000000000⟩, 0⟩,
  ⟨⟨1093, 0, []⟩, ⟨1093, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23023)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32775, 1, true, 2747⟩], 0x4000000000000000000000000⟩, 0⟩,
  ⟨⟨1111, 0, []⟩, ⟨1111, #v[((Nat.shiftLeft 1 36091)), 0, ((Nat.shiftLeft 1 29470)), 0, ((Nat.shiftLeft 1 36141)), (decodePositions 10 0x4826086010fc301d93c2ad4852df063be086a4097b81053), 0, ((Nat.shiftLeft 1 3424) ||| (Nat.shiftLeft 1 30287)), (decodePositions 5 0x764f0ab520b7f40f5981e42), 0, (decodePositions 4 0xed181da103b2780ac6), 0, ((Nat.shiftLeft 1 16909)), (decodePositions 4 0x910608b100f5980ac6), (decodePositions 7 0x21c74428883dc805dec07acc08b180ac6), 0, ((Nat.shiftLeft 1 6259)), 0, ((Nat.shiftLeft 1 8797)), ((Nat.shiftLeft 1 30287) ||| (Nat.shiftLeft 1 34065)), ((Nat.shiftLeft 1 12767)), ((Nat.shiftLeft 1 4908)), (decodePositions 12 0x10e3a1d93c381606e9d0ab52117981a39831df0639c086a408b180e85), ((Nat.shiftLeft 1 881))], [⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 1), 15511, 11, false, 1111⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 4), 1828, 0, false, 1828⟩, ⟨(some 6), 26329, 4, true, 1978⟩, ⟨(some 7), 6031, 5, false, 5217⟩, ⟨(some 9), 32809, 1, false, 9294⟩], 0x2023a004002100200008000006a19004000060001868000009b00200000800010⟩, 0⟩,
  ⟨⟨1120, 0, []⟩, ⟨1120, #v[0, ((Nat.shiftLeft 1 25732)), ((Nat.shiftLeft 1 36158) ||| (Nat.shiftLeft 1 38274)), (decodePositions 6 0x4d3c883090d338119480f0e011c5), ((Nat.shiftLeft 1 22517)), (decodePositions 4 0x117e61c3b427fc02aea), ((Nat.shiftLeft 1 36158)), 0, 0, ((Nat.shiftLeft 1 36158) ||| (Nat.shiftLeft 1 36694)), ((Nat.shiftLeft 1 6228)), ((Nat.shiftLeft 1 36694)), (decodePositions 4 0x112de1f29406ab004ba), ((Nat.shiftLeft 1 10986) ||| (Nat.shiftLeft 1 33545) ||| (Nat.shiftLeft 1 39545)), (decodePositions 4 0x134f21c3b4232902641), ((Nat.shiftLeft 1 4874) ||| (Nat.shiftLeft 1 25732) ||| (Nat.shiftLeft 1 31909)), 0, 0, ((Nat.shiftLeft 1 4822)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1153) ||| (Nat.shiftLeft 1 25732))], [⟨(some 0), 1303, 0, false, 1303⟩, ⟨(some 1), 15520, 11, false, 1120⟩, ⟨(some 2), 4007, 10, true, 3767⟩, ⟨(some 3), 4704, 10, false, 3978⟩, ⟨(some 4), 1833, 10, false, 1193⟩, ⟨(some 5), 20945, 10, false, 6797⟩, ⟨(some 6), 26345, 1, false, 11733⟩, ⟨(some 8), 878, 0, false, 878⟩, ⟨(some 9), 32825, 4, false, 6401⟩], 0x400000000000020000000051018030b0040020400000000820200841c28020000⟩, 0⟩,
  ⟨⟨1138, 0, []⟩, ⟨1138, #v[0, 0, 0, ((Nat.shiftLeft 1 25276)), 0, ((Nat.shiftLeft 1 25423) ||| (Nat.shiftLeft 1 36426)), 0, ((Nat.shiftLeft 1 99) ||| (Nat.shiftLeft 1 5602) ||| (Nat.shiftLeft 1 9299)), ((Nat.shiftLeft 1 28126)), ((Nat.shiftLeft 1 26733) ||| (Nat.shiftLeft 1 27541)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1251016c6812298093e), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2925) ||| (Nat.shiftLeft 1 5629)), 0], [⟨(some 0), 1286, 9, false, 878⟩, ⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 8), 946, 0, false, 946⟩, ⟨(some 9), 32788, 12, false, 12866⟩], 0xa00000000000000009000000000000000002010801200000800002000000000⟩, 0⟩,
  ⟨⟨1142, 0, []⟩, ⟨1142, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19708)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15542, 11, false, 874⟩], 0x80000000000000000000⟩, 0⟩,
  ⟨⟨1182, 0, []⟩, ⟨1182, #v[0, 0, ((Nat.shiftLeft 1 1608)), 0, 0, 0, ((Nat.shiftLeft 1 3989)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4751, 0, true, 2361⟩, ⟨(some 8), 862, 0, false, 862⟩], 0x8000000000004000000⟩, 0⟩
]

private theorem mhnbReplayRows10_3_checked : mhnbReplayRows10_3.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_3_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_3 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
