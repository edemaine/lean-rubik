module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_80 : List RawMixedReplayRow := [
  ⟨⟨3095, 0, []⟩, ⟨3095, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8643)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1009)), ((Nat.shiftLeft 1 1009) ||| (Nat.shiftLeft 1 8643)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32655)), 0, 0, 0], [⟨(some 0), 3772, 4, true, 451⟩, ⟨(some 1), 18214, 12, true, 6053⟩, ⟨(some 8), 1887, 0, false, 1887⟩], 0x20000000000000081100000000000000000000000200000000000000⟩, 0⟩,
  ⟨⟨3380, 0, []⟩, ⟨3380, #v[(decodePositions 5 0x7a860cd1603ff407d380769), (decodePositions 6 0x39ff039af06b700ced00fb7800f0), (decodePositions 10 0x41048599b0ad2214b98249c048a808d3e07dbc04118079f), ((Nat.shiftLeft 1 4007) ||| (Nat.shiftLeft 1 4093) ||| (Nat.shiftLeft 1 35929)), (decodePositions 4 0xcff21666c2a49848a8), ((Nat.shiftLeft 1 1437) ||| (Nat.shiftLeft 1 4093) ||| (Nat.shiftLeft 1 26251)), (decodePositions 7 0x1e79439ff048a80735e0d6e019da01f6f), (decodePositions 5 0x8c5910cb61ea18334580fa7), (decodePositions 4 0x10cb619a2c07d380769), (decodePositions 6 0x2ccd8569109270122a00de580823), ((Nat.shiftLeft 1 26251)), ((Nat.shiftLeft 1 11425) ||| (Nat.shiftLeft 1 18744) ||| (Nat.shiftLeft 1 29290)), (decodePositions 4 0xb336124e024540469f), ((Nat.shiftLeft 1 26251) ||| (Nat.shiftLeft 1 31366) ||| (Nat.shiftLeft 1 35929)), ((Nat.shiftLeft 1 26251)), (decodePositions 7 0x208242ccd8558c08d3e0d6e019da00823), ((Nat.shiftLeft 1 1897)), (decodePositions 8 0xf3ca1cff8390d05529091500d6e019da01f6f), (decodePositions 6 0x4dd68726a09270122a019da02ca1), (decodePositions 4 0x118b203ff407d380769), ((Nat.shiftLeft 1 4007) ||| (Nat.shiftLeft 1 26251) ||| (Nat.shiftLeft 1 35929)), (decodePositions 9 0x73fe0c52e0d6e019da032d003ede047c803cf800f0), ((Nat.shiftLeft 1 1437) ||| (Nat.shiftLeft 1 4007) ||| (Nat.shiftLeft 1 26251)), ((Nat.shiftLeft 1 18079) ||| (Nat.shiftLeft 1 18600) ||| (Nat.shiftLeft 1 25239))], [⟨(some 0), 3960, 4, false, 384⟩, ⟨(some 1), 18498, 2, false, 5329⟩, ⟨(some 2), 3596, 0, false, 3596⟩, ⟨(some 3), 3089, 10, false, 1235⟩, ⟨(some 4), 2993, 10, false, 1473⟩, ⟨(some 5), 20661, 15, false, 1473⟩, ⟨(some 6), 28581, 15, false, 1235⟩, ⟨(some 7), 7700, 1, false, 3596⟩, ⟨(some 8), 1977, 0, false, 1977⟩, ⟨(some 9), 33623, 1, false, 1977⟩], 0x8282a2480680d02510a020524020342140200210b0680d0840c4290050a5048168⟩, 0⟩,
  ⟨⟨3384, 0, []⟩, ⟨3384, #v[0, ((Nat.shiftLeft 1 20768) ||| (Nat.shiftLeft 1 33328)), (decodePositions 4 0x138b02253421ff0034d), 0, 0, 0, (decodePositions 6 0x44a684d5007e4c0659808ad8085e), 0, 0, ((Nat.shiftLeft 1 9712) ||| (Nat.shiftLeft 1 16166) ||| (Nat.shiftLeft 1 33328)), 0, ((Nat.shiftLeft 1 16166)), ((Nat.shiftLeft 1 20768) ||| (Nat.shiftLeft 1 30171)), 0, 0, ((Nat.shiftLeft 1 4443) ||| (Nat.shiftLeft 1 10152)), 0, 0, ((Nat.shiftLeft 1 35149)), 0, 0, 0, 0, ((Nat.shiftLeft 1 845))], [⟨(some 0), 4076, 0, true, 3404⟩, ⟨(some 1), 18506, 9, true, 3404⟩, ⟨(some 8), 1954, 0, false, 1954⟩, ⟨(some 9), 33684, 9, false, 1954⟩], 0x4000000000008000000040800000200800003010000018180000000181901000⟩, 0⟩,
  ⟨⟨3385, 0, []⟩, ⟨3385, #v[0, ((Nat.shiftLeft 1 13991)), ((Nat.shiftLeft 1 5404) ||| (Nat.shiftLeft 1 9791)), 0, ((Nat.shiftLeft 1 1408) ||| (Nat.shiftLeft 1 20043)), ((Nat.shiftLeft 1 37964)), 0, 0, 0, ((Nat.shiftLeft 1 7143)), 0, ((Nat.shiftLeft 1 13991)), ((Nat.shiftLeft 1 19391)), 0, 0, ((Nat.shiftLeft 1 7393)), 0, ((Nat.shiftLeft 1 3852)), (decodePositions 5 0x9cd2113261fef0177981be7), 0, 0, ((Nat.shiftLeft 1 2241)), 0, ((Nat.shiftLeft 1 6616) ||| (Nat.shiftLeft 1 13985))], [⟨(some 2), 3523, 10, false, 1399⟩, ⟨(some 3), 3036, 9, true, 1950⟩, ⟨(some 5), 20695, 2, true, 1183⟩, ⟨(some 6), 28615, 0, true, 7111⟩, ⟨(some 7), 7705, 3, true, 2384⟩, ⟨(some 8), 1955, 0, false, 1955⟩], 0x22000040000000a208000001000000008200000800000000002018000042004000⟩, 0⟩,
  ⟨⟨3386, 0, []⟩, ⟨3386, #v[((Nat.shiftLeft 1 16432)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2785) ||| (Nat.shiftLeft 1 21320)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4077)), 0, 0, 0, 0], [⟨(some 0), 4074, 10, false, 3985⟩, ⟨(some 1), 18504, 9, true, 3402⟩, ⟨(some 9), 33686, 6, false, 3449⟩], 0x40000000000000000000000000000060000000000000000000400⟩, 0⟩,
  ⟨⟨3387, 0, []⟩, ⟨3387, #v[((Nat.shiftLeft 1 31945)), 0, 0, ((Nat.shiftLeft 1 6753) ||| (Nat.shiftLeft 1 15470)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25896)), ((Nat.shiftLeft 1 6688)), ((Nat.shiftLeft 1 19727)), ((Nat.shiftLeft 1 6688) ||| (Nat.shiftLeft 1 11443)), ((Nat.shiftLeft 1 6688)), ((Nat.shiftLeft 1 38313)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6753)), 0, 0, 0], [⟨(some 0), 4075, 10, true, 1843⟩, ⟨(some 1), 18505, 2, true, 5383⟩, ⟨(some 8), 1952, 0, false, 1952⟩, ⟨(some 9), 33687, 12, true, 6281⟩], 0x40000000000000000001200401001004000000000000040800000200⟩, 0⟩,
  ⟨⟨3402, 0, []⟩, ⟨3402, #v[0, 0, ((Nat.shiftLeft 1 6170)), 0, ((Nat.shiftLeft 1 22050)), ((Nat.shiftLeft 1 6416)), ((Nat.shiftLeft 1 6170)), 0, 0, ((Nat.shiftLeft 1 31828)), 0, ((Nat.shiftLeft 1 28732)), 0, 0, ((Nat.shiftLeft 1 6416)), 0, 0, ((Nat.shiftLeft 1 22050)), 0, 0, ((Nat.shiftLeft 1 6416)), 0, 0, ((Nat.shiftLeft 1 3639) ||| (Nat.shiftLeft 1 22050) ||| (Nat.shiftLeft 1 28732))], [⟨(some 0), 4058, 4, false, 151⟩, ⟨(some 1), 18524, 7, false, 8935⟩, ⟨(some 3), 3025, 10, false, 1302⟩, ⟨(some 6), 28630, 14, false, 5363⟩], 0xc000000800000000200000004000000008000020000000080800400000800000⟩, 0⟩,
  ⟨⟨3404, 0, []⟩, ⟨3404, #v[((Nat.shiftLeft 1 13653) ||| (Nat.shiftLeft 1 39401)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18491)), 0, 0, ((Nat.shiftLeft 1 8629)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39401)), 0, 0, 0, 0], [⟨(some 1), 18522, 7, false, 5335⟩, ⟨(some 4), 2918, 6, true, 876⟩, ⟨(some 8), 1947, 0, false, 1947⟩], 0x400000000000000000000000001000000000100000000000000020⟩, 0⟩
]

private theorem mhnbReplayRows12_80_checked : mhnbReplayRows12_80.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_80_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_80 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_80_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
