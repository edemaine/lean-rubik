module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_29 : List RawMixedReplayRow := [
  ⟨⟨6153, 0, []⟩,
    ⟨6153, rawLanesWithFallback 6153 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22639)), 0, ((Nat.shiftLeft 1 6991)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6991) ||| (Nat.shiftLeft 1 21372)), ((Nat.shiftLeft 1 21571)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6991) ||| (Nat.shiftLeft 1 22639))], [⟨(some 0), 6348, 3, true, 2026⟩, ⟨(some 3), 9767, 4, false, 8085⟩, ⟨(some 6), 21153, 8, false, 5997⟩], 0x100000000000000000000000000000002104000000000002000001000000000000⟩,
    0⟩,
  ⟨⟨6155, 0, []⟩,
    ⟨6155, rawLanesWithFallback 6155 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11476)), 0, ((Nat.shiftLeft 1 11476)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11476)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11476)), 0], [⟨(some 1), 10469, 11, false, 1837⟩], 0x10000000000000000400000000000000010000040000000000000000000000⟩,
    0⟩,
  ⟨⟨6163, 0, []⟩,
    ⟨6163, rawLanesWithFallback 6163 0 #v[((Nat.shiftLeft 1 20134)), 0, ((Nat.shiftLeft 1 17809) ||| (Nat.shiftLeft 1 37302)), (decodePositions 6 0x421987ad20c358160bc275301cf0), ((Nat.shiftLeft 1 17970)), (decodePositions 6 0x469184c430650005ce008d7800ca), ((Nat.shiftLeft 1 19928) ||| (Nat.shiftLeft 1 37302)), ((Nat.shiftLeft 1 20134)), 0, ((Nat.shiftLeft 1 2839) ||| (Nat.shiftLeft 1 17809)), ((Nat.shiftLeft 1 14493) ||| (Nat.shiftLeft 1 16035) ||| (Nat.shiftLeft 1 18855)), ((Nat.shiftLeft 1 17970) ||| (Nat.shiftLeft 1 40096) ||| (Nat.shiftLeft 1 40125)), 0, (decodePositions 5 0x916f0b05e1585c2913803a2), (decodePositions 4 0xac2e13a981de9012de), ((Nat.shiftLeft 1 2852) ||| (Nat.shiftLeft 1 19928) ||| (Nat.shiftLeft 1 37302)), 0, ((Nat.shiftLeft 1 26785) ||| (Nat.shiftLeft 1 37302)), ((Nat.shiftLeft 1 17970) ||| (Nat.shiftLeft 1 40096)), 0, 0, 0, (decodePositions 5 0x90ab10874165a0198600edb), 0], [⟨(some 0), 6339, 8, true, 2039⟩, ⟨(some 1), 10487, 2, false, 1193⟩, ⟨(some 2), 9026, 9, false, 3509⟩, ⟨(some 4), 6879, 0, false, 6879⟩, ⟨(some 5), 791, 0, false, 791⟩, ⟨(some 8), 36149, 9, false, 6446⟩, ⟨(some 9), 7628, 0, false, 7628⟩], 0x1018000000000100300000511a0300000c00a010000100090300448d00800020⟩,
    0⟩,
  ⟨⟨6177, 0, []⟩,
    ⟨6177, rawLanesWithFallback 6177 0 #v[((Nat.shiftLeft 1 21395) ||| (Nat.shiftLeft 1 31634)), (decodePositions 5 0x9c961238823b70434705899), ((Nat.shiftLeft 1 26571) ||| (Nat.shiftLeft 1 40159)), 0, ((Nat.shiftLeft 1 32372)), 0, ((Nat.shiftLeft 1 22809)), 0, 0, ((Nat.shiftLeft 1 20569) ||| (Nat.shiftLeft 1 22681)), 0, ((Nat.shiftLeft 1 26204) ||| (Nat.shiftLeft 1 31648)), 0, 0, 0, 0, (decodePositions 4 0xcfa214e5c29c98481c), (decodePositions 4 0x139be23b70434707ba0), ((Nat.shiftLeft 1 34446)), 0, 0, ((Nat.shiftLeft 1 31648)), 0, 0], [⟨(some 0), 6324, 9, false, 1487⟩, ⟨(some 1), 10449, 11, false, 1487⟩, ⟨(some 2), 9082, 11, true, 6416⟩, ⟨(some 3), 9833, 11, true, 6117⟩, ⟨(some 6), 21177, 9, true, 6117⟩, ⟨(some 9), 7647, 0, false, 7647⟩], 0x400000000a0701000000000000108000030000000080000400004003402⟩,
    0⟩,
  ⟨⟨6179, 0, []⟩,
    ⟨6179, rawLanesWithFallback 6179 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21106)), ((Nat.shiftLeft 1 4183) ||| (Nat.shiftLeft 1 9311) ||| (Nat.shiftLeft 1 25139)), 0, ((Nat.shiftLeft 1 18789)), 0, 0, ((Nat.shiftLeft 1 30067)), ((Nat.shiftLeft 1 9159) ||| (Nat.shiftLeft 1 14387) ||| (Nat.shiftLeft 1 23523)), ((Nat.shiftLeft 1 3647) ||| (Nat.shiftLeft 1 37208)), 0, ((Nat.shiftLeft 1 19842) ||| (Nat.shiftLeft 1 23345) ||| (Nat.shiftLeft 1 30463)), ((Nat.shiftLeft 1 7416) ||| (Nat.shiftLeft 1 29024)), 0, 0, 0, 0, (decodePositions 4 0xdf541b570160381057), ((Nat.shiftLeft 1 3471))], [⟨(some 0), 6327, 11, true, 6183⟩, ⟨(some 2), 9080, 6, true, 1197⟩, ⟨(some 4), 6861, 11, true, 5849⟩, ⟨(some 5), 749, 0, true, 747⟩, ⟨(some 7), 26189, 5, true, 6814⟩, ⟨(some 8), 36227, 13, false, 6183⟩, ⟨(some 9), 7649, 0, false, 7649⟩], 0x400408000000000001060800002900002000000200004040200000000000000000⟩,
    0⟩,
  ⟨⟨6183, 0, []⟩,
    ⟨6183, rawLanesWithFallback 6183 0 #v[0, (decodePositions 4 0x116d42212c33470533c), 0, 0, ((Nat.shiftLeft 1 35690) ||| (Nat.shiftLeft 1 38987)), 0, ((Nat.shiftLeft 1 20745)), 0, 0, (decodePositions 4 0x121641a5cc299e050b4), 0, ((Nat.shiftLeft 1 27638) ||| (Nat.shiftLeft 1 37123)), ((Nat.shiftLeft 1 22255) ||| (Nat.shiftLeft 1 26995)), 0, 0, ((Nat.shiftLeft 1 34891) ||| (Nat.shiftLeft 1 39339)), 0, ((Nat.shiftLeft 1 21308)), ((Nat.shiftLeft 1 26254)), 0, 0, ((Nat.shiftLeft 1 21411)), 0, (decodePositions 4 0xcd1c14cf0285a04a4e)], [⟨(some 0), 6323, 0, false, 6323⟩, ⟨(some 1), 10455, 11, false, 1475⟩, ⟨(some 4), 6846, 5, true, 149⟩, ⟨(some 7), 26197, 6, false, 7136⟩, ⟨(some 8), 36231, 13, false, 6179⟩, ⟨(some 9), 7633, 0, false, 7633⟩], 0x404000010000008000100040000000500840001810000000080000600000103000⟩,
    0⟩,
  ⟨⟨6202, 0, []⟩,
    ⟨6202, rawLanesWithFallback 6202 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40307)), ((Nat.shiftLeft 1 21731)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40307)), 0, 0, ((Nat.shiftLeft 1 24976)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24976))], [⟨(some 4), 6897, 9, true, 6183⟩, ⟨(some 5), 796, 10, false, 316⟩, ⟨(some 6), 21202, 8, false, 7136⟩, ⟨(some 8), 36212, 1, true, 6356⟩], 0x40000000000001000000040000000000000000000004002000000000000000000⟩,
    0⟩,
  ⟨⟨6205, 0, []⟩,
    ⟨6205, rawLanesWithFallback 6205 0 #v[0, ((Nat.shiftLeft 1 7523) ||| (Nat.shiftLeft 1 22167) ||| (Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 2335) ||| (Nat.shiftLeft 1 25910)), ((Nat.shiftLeft 1 2995) ||| (Nat.shiftLeft 1 19648)), ((Nat.shiftLeft 1 7523) ||| (Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 2995) ||| (Nat.shiftLeft 1 19648) ||| (Nat.shiftLeft 1 36475)), 0, 0, ((Nat.shiftLeft 1 23065)), (decodePositions 5 0x65360c61a1644c2b4b81d63), ((Nat.shiftLeft 1 4518)), (decodePositions 5 0x65360b44a15a5c1c1b81d63), ((Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 6454) ||| (Nat.shiftLeft 1 8751)), ((Nat.shiftLeft 1 23065)), ((Nat.shiftLeft 1 28743)), 0, ((Nat.shiftLeft 1 23077) ||| (Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 2335) ||| (Nat.shiftLeft 1 23077) ||| (Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 15707)), 0, ((Nat.shiftLeft 1 7523) ||| (Nat.shiftLeft 1 22167)), ((Nat.shiftLeft 1 4518) ||| (Nat.shiftLeft 1 31995)), ((Nat.shiftLeft 1 7523) ||| (Nat.shiftLeft 1 22803) ||| (Nat.shiftLeft 1 25910))], [⟨(some 0), 6296, 6, false, 1383⟩, ⟨(some 1), 10521, 2, false, 1383⟩, ⟨(some 8), 36202, 1, true, 6205⟩, ⟨(some 9), 7587, 9, true, 6205⟩], 0x40c80b000008008110200080001001200c0800b030040000010220000801300000⟩,
    0⟩,
  ⟨⟨6211, 0, []⟩,
    ⟨6211, rawLanesWithFallback 6211 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17117)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17075)), 0, 0], [⟨(some 3), 9731, 15, true, 1245⟩], 0x80000000000000000000008000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6214, 0, []⟩,
    ⟨6214, rawLanesWithFallback 6214 0 #v[((Nat.shiftLeft 1 4905) ||| (Nat.shiftLeft 1 25593)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25593)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6293, 8, false, 2073⟩, ⟨(some 1), 10535, 11, false, 2073⟩], 0x400000000000000000000000000000000000000000006⟩,
    0⟩,
  ⟨⟨6229, 0, []⟩,
    ⟨6229, rawLanesWithFallback 6229 0 #v[0, ((Nat.shiftLeft 1 21054)), ((Nat.shiftLeft 1 20686)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28666)), 0, 0, 0, ((Nat.shiftLeft 1 26525)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28761)), 0, 0, 0, 0, 0], [⟨(some 0), 6272, 6, true, 2747⟩, ⟨(some 2), 9020, 1, true, 3092⟩, ⟨(some 3), 9778, 5, false, 1167⟩, ⟨(some 9), 7659, 0, false, 7659⟩], 0x400000000000000000020000000000100000000000100001000⟩,
    0⟩,
  ⟨⟨6237, 0, []⟩,
    ⟨6237, rawLanesWithFallback 6237 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23821)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23821)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9780, 1, false, 8908⟩, ⟨(some 4), 6931, 0, false, 6931⟩], 0x40000000000000000004000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_29_checked : apcqiReplayRows9_29.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_29_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_29 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_29_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
