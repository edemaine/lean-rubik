module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_2 : List RawMixedReplayRow := [
  ⟨⟨2252, 0, []⟩,
    ⟨2252, rawLanesWithFallback 2252 0 #v[0, 0, 0, (decodePositions 4 0x5a0009d8402d300007), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 2252, 0, false, 2252⟩], 0x200000000⟩,
    0⟩,
  ⟨⟨2281, 0, []⟩,
    ⟨2281, rawLanesWithFallback 2281 0 #v[0, 0, (decodePositions 10 0x45ce03d9c01a18020b002ae002a5004f40074800e580136), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 16 0x13a901c120214402c0804e50086200d940185802c9a059240b238164302bf6055d40a9f81511), 0, 0, 0, 0, 0], [⟨none, 2281, 0, false, 2281⟩, ⟨(some 0), 4461, 10, true, 1978⟩, ⟨(some 1), 17425, 12, true, 1978⟩, ⟨(some 3), 2736, 10, false, 2281⟩, ⟨(some 4), 2760, 0, false, 2760⟩, ⟨(some 6), 25321, 8, false, 2281⟩, ⟨(some 8), 2587, 0, false, 2587⟩, ⟨(some 9), 31105, 3, false, 2587⟩], 0x1a98000000000000000000000000000000000000000000c400000⟩,
    0⟩,
  ⟨⟨2361, 0, []⟩,
    ⟨2361, rawLanesWithFallback 2361 0 #v[0, 0, (decodePositions 4 0x10834042dc06b6807f9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xddb8185e4085b807f9), 0, 0], [⟨(some 0), 4500, 10, true, 1820⟩, ⟨(some 1), 17479, 3, true, 7397⟩, ⟨(some 8), 2604, 0, false, 2604⟩, ⟨(some 9), 31159, 8, false, 5217⟩], 0x3010000000000000000000000000000000000000000000000000181800000⟩,
    0⟩,
  ⟨⟨2587, 0, []⟩,
    ⟨2587, rawLanesWithFallback 2587 0 #v[((Nat.shiftLeft 1 1971) ||| (Nat.shiftLeft 1 16913)), 0, 0, (decodePositions 17 0x7dc10e3d61a77017c602f01052e604930052c8081a00f6601e9403d00077e00eda01c0c014600201), 0, 0, 0, 0, ((Nat.shiftLeft 1 16913)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1971)), ((Nat.shiftLeft 1 16913)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16913)), 0, 0, 0, 0], [⟨none, 2587, 0, false, 2587⟩, ⟨(some 0), 4875, 10, false, 165⟩, ⟨(some 1), 17687, 5, true, 6405⟩, ⟨(some 2), 2604, 0, false, 2604⟩, ⟨(some 3), 2624, 10, false, 1111⟩, ⟨(some 4), 2536, 10, false, 1828⟩, ⟨(some 8), 2281, 0, false, 2281⟩, ⟨(some 9), 31367, 8, false, 19833⟩], 0x2000000000000010100000000000000800000000000c0e00000006⟩,
    0⟩,
  ⟨⟨2604, 0, []⟩,
    ⟨2604, rawLanesWithFallback 2604 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28332)), 0, 0, ((Nat.shiftLeft 1 3436)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28332)), 0, 0, ((Nat.shiftLeft 1 3436)), 0], [⟨(some 2), 2624, 10, false, 1111⟩, ⟨(some 3), 2536, 10, false, 1828⟩, ⟨(some 4), 2587, 0, false, 2587⟩, ⟨(some 5), 23484, 6, false, 2587⟩], 0x100000000100000000000000008000000080000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2638, 0, []⟩,
    ⟨2638, rawLanesWithFallback 2638 0 #v[0, 0, (decodePositions 4 0x13536037e4055680514), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xdc421ac702bbf02b5e), 0, 0, 0, 0, 0], [⟨(some 3), 2582, 10, false, 1886⟩, ⟨(some 6), 25678, 14, false, 1886⟩], 0x2000000000000000000000000000000000000000000004000000⟩,
    0⟩,
  ⟨⟨2721, 0, []⟩,
    ⟨2721, rawLanesWithFallback 2721 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2041) ||| (Nat.shiftLeft 1 34492)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2041) ||| (Nat.shiftLeft 1 32345)), 0, 0], [⟨(some 0), 4740, 10, false, 1820⟩, ⟨(some 1), 17791, 5, false, 7397⟩], 0x10000000000000000000000000000000000000000000000600000000000⟩,
    0⟩,
  ⟨⟨2760, 0, []⟩,
    ⟨2760, rawLanesWithFallback 2760 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 8 0x113a0189c0087000b40003c0003c0002400018), 0, 0, 0, 0, 0], [⟨(some 5), 23640, 14, false, 2281⟩, ⟨(some 7), 5646, 1, false, 2281⟩], 0x5000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3094, 0, []⟩,
    ⟨3094, rawLanesWithFallback 3094 0 #v[((Nat.shiftLeft 1 4035) ||| (Nat.shiftLeft 1 19145)), 0, 0, (decodePositions 8 0xf7e60dc881a5f8348301f0e03578069100af3), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19145)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19145)), 0, 0, 0, 0], [⟨(some 0), 3773, 10, true, 165⟩, ⟨(some 1), 18215, 3, false, 6405⟩, ⟨(some 3), 3375, 10, false, 946⟩, ⟨(some 8), 1886, 0, false, 1886⟩, ⟨(some 9), 33333, 13, false, 6113⟩], 0x2000000000000000000000000100000000000000000c0c00000006⟩,
    0⟩,
  ⟨⟨3378, 0, []⟩,
    ⟨3378, rawLanesWithFallback 3378 0 #v[0, ((Nat.shiftLeft 1 2779) ||| (Nat.shiftLeft 1 3485)), 0, 0, 0, 0, (decodePositions 4 0x9ada12a6422f484575), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 3378, 0, false, 3378⟩, ⟨(some 1), 18500, 2, false, 8929⟩, ⟨(some 8), 1978, 0, false, 1978⟩, ⟨(some 9), 33619, 1, false, 1978⟩], 0x18100000000000000800⟩,
    0⟩,
  ⟨⟨3446, 0, []⟩,
    ⟨3446, rawLanesWithFallback 3446 0 #v[((Nat.shiftLeft 1 4253) ||| (Nat.shiftLeft 1 29054)), 0, 0, ((Nat.shiftLeft 1 4253)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29054)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2903, 13, true, 33⟩, ⟨(some 5), 20724, 12, true, 33⟩], 0x400000000000004000000020⟩,
    0⟩,
  ⟨⟨3507, 0, []⟩,
    ⟨3507, rawLanesWithFallback 3507 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4036) ||| (Nat.shiftLeft 1 26117)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19141) ||| (Nat.shiftLeft 1 25641))], [⟨(some 0), 3955, 10, true, 883⟩, ⟨(some 1), 18626, 10, true, 9294⟩], 0xc000000000000000000000000000000000000000000000000000600000000000⟩,
    0⟩,
  ⟨⟨3624, 0, []⟩,
    ⟨3624, rawLanesWithFallback 3624 0 #v[0, 0, 0, ((Nat.shiftLeft 1 4392)), 0, ((Nat.shiftLeft 1 4392)), 0, 0, ((Nat.shiftLeft 1 25440)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25440)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4837, 10, false, 883⟩, ⟨(some 4), 883, 0, false, 883⟩], 0x8000000000000000080000000400004000000000⟩,
    0⟩,
  ⟨⟨3629, 0, []⟩,
    ⟨3629, rawLanesWithFallback 3629 0 #v[0, ((Nat.shiftLeft 1 4417) ||| (Nat.shiftLeft 1 29612)), 0, 0, ((Nat.shiftLeft 1 4417) ||| (Nat.shiftLeft 1 30194)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2998, 7, false, 33⟩, ⟨(some 1), 19229, 10, true, 9286⟩], 0x600000001000⟩,
    0⟩,
  ⟨⟨3767, 0, []⟩,
    ⟨3767, rawLanesWithFallback 3767 0 #v[0, (decodePositions 4 0x270604a9005b8809f7), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x91ae121b005b8809f7), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3100, 4, true, 33⟩, ⟨(some 1), 18884, 12, false, 9286⟩, ⟨(some 8), 3996, 9, false, 2604⟩, ⟨(some 9), 33983, 1, false, 5217⟩], 0xc0c00000000000000000000000000000000000301000⟩,
    0⟩,
  ⟨⟨3978, 0, []⟩,
    ⟨3978, rawLanesWithFallback 3978 0 #v[0, ((Nat.shiftLeft 1 4579) ||| (Nat.shiftLeft 1 4685)), 0, 0, 0, 0, (decodePositions 4 0x99e212894245e84841), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 3978, 0, false, 3978⟩, ⟨(some 1), 19100, 12, false, 8929⟩, ⟨(some 8), 3781, 0, true, 2587⟩, ⟨(some 9), 34222, 1, true, 2587⟩], 0x18100000000000000800⟩,
    0⟩,
  ⟨⟨5167, 0, []⟩,
    ⟨5167, rawLanesWithFallback 5167 0 #v[0, 0, (decodePositions 16 0x128ca20f84409688129101b62007c3ecb871e10c2ca17dec2f5685ea90bbfe15bcc1c03831a3), 0, (decodePositions 4 0x128ca204b438f085ea9), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x107c2204a430b285ead), 0, 0, 0, 0, (decodePositions 4 0x128ca204b430b285ead), (decodePositions 16 0x128ca20f84409688129101b62007c3ecb871e10c2ca17dec2f5685ea90bbfe15bcc1c03831a3), 0, 0, (decodePositions 4 0x107c2204a438f085ea9), 0, 0], [⟨(some 0), 5176, 0, false, 5176⟩, ⟨(some 1), 11527, 3, false, 5176⟩, ⟨(some 2), 5118, 9, false, 2281⟩, ⟨(some 4), 5646, 1, false, 2281⟩, ⟨(some 5), 2281, 0, false, 2281⟩, ⟨(some 7), 25321, 8, false, 2281⟩, ⟨(some 8), 40015, 1, false, 8791⟩, ⟨(some 9), 8791, 0, false, 8791⟩], 0x301000001c9b0200000000000406000000000000000000020600193800000⟩,
    0⟩,
  ⟨⟨5217, 0, []⟩,
    ⟨5217, rawLanesWithFallback 5217 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21524)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21524)), ((Nat.shiftLeft 1 21524)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21524)), 0], [⟨(some 2), 5105, 7, true, 1978⟩, ⟨(some 3), 5586, 11, false, 5378⟩, ⟨(some 4), 5698, 5, false, 1111⟩, ⟨(some 7), 25347, 11, false, 2587⟩], 0x80000000000000000000040004000000000000000000000000002000000000⟩,
    0⟩,
  ⟨⟨5378, 0, []⟩,
    ⟨5378, rawLanesWithFallback 5378 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21221)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 25664, 11, true, 1978⟩], 0x40000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5425, 0, []⟩,
    ⟨5425, rawLanesWithFallback 5425 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23623)), (decodePositions 4 0x1280e20ae436cb85c49), ((Nat.shiftLeft 1 28039)), 0, 0, ((Nat.shiftLeft 1 28039)), 0, ((Nat.shiftLeft 1 28039)), 0, (decodePositions 4 0xe5f21b62430e385c57), ((Nat.shiftLeft 1 23623)), ((Nat.shiftLeft 1 23623)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28039)), 0, 0, ((Nat.shiftLeft 1 23623)), 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 1), 11911, 5, true, 5441⟩, ⟨(some 2), 5432, 9, true, 1111⟩, ⟨(some 3), 5441, 0, false, 5441⟩, ⟨(some 4), 5446, 5, true, 1111⟩, ⟨(some 6), 23335, 5, false, 5441⟩, ⟨(some 8), 39751, 8, false, 9055⟩, ⟨(some 9), 9055, 0, false, 9055⟩], 0x200000000100000000000002008406000080000800000000820604000000000⟩,
    0⟩,
  ⟨⟨5441, 0, []⟩,
    ⟨5441, rawLanesWithFallback 5441 0 #v[((Nat.shiftLeft 1 25030) ||| (Nat.shiftLeft 1 37894)), 0, 0, ((Nat.shiftLeft 1 25030)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37894)), 0, 0, 0, ((Nat.shiftLeft 1 25030)), 0, ((Nat.shiftLeft 1 25030) ||| (Nat.shiftLeft 1 37894)), 0, 0, ((Nat.shiftLeft 1 37894)), 0, 0, 0, 0], [⟨(some 2), 5446, 5, true, 1111⟩, ⟨(some 4), 5432, 9, true, 1111⟩, ⟨(some 8), 39760, 2, true, 6987⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x400000060000008000000000020000000000000000001000000600⟩,
    0⟩,
  ⟨⟨5622, 0, []⟩,
    ⟨5622, rawLanesWithFallback 5622 0 #v[0, 0, (decodePositions 16 0x1321e250144160881111016a2019c403187b870beda17da42f8d85e5f0b956158f4230983749), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 16 0x1111e204ec4036880690ff7e1f964398086d2b0c38a17d9c2fb185e950bc6214d8c257b8326d), 0, 0, 0, 0, 0], [⟨(some 0), 5441, 0, false, 5441⟩, ⟨(some 1), 12103, 3, false, 5441⟩, ⟨(some 2), 5646, 1, false, 2281⟩, ⟨(some 4), 5118, 9, false, 2281⟩, ⟨(some 5), 2736, 10, false, 2281⟩, ⟨(some 7), 25776, 2, false, 2281⟩, ⟨(some 8), 40198, 7, false, 5441⟩, ⟨(some 9), 9224, 6, false, 5441⟩], 0x1c380000000000000000000000000000000000000000199800000⟩,
    0⟩,
  ⟨⟨5821, 0, []⟩,
    ⟨5821, rawLanesWithFallback 5821 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1380a236ec2a2b053ff), 0, 0, 0, (decodePositions 4 0x12194242002b6985139), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5840, 6, true, 1312⟩, ⟨(some 1), 10261, 2, true, 1312⟩, ⟨(some 8), 36613, 1, true, 1138⟩, ⟨(some 9), 7729, 0, false, 7729⟩], 0xc0c00000000c0c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5849, 0, []⟩,
    ⟨5849, rawLanesWithFallback 5849 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5315) ||| (Nat.shiftLeft 1 21343)), ((Nat.shiftLeft 1 21343)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5315)), 0], [⟨(some 2), 9233, 6, true, 6117⟩, ⟨(some 7), 26008, 8, true, 12866⟩], 0x400000000000000000000000000000000000001000100000000000000000000⟩,
    0⟩,
  ⟨⟨5854, 0, []⟩,
    ⟨5854, rawLanesWithFallback 5854 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18995)), 0, 0, ((Nat.shiftLeft 1 21087)), (decodePositions 4 0xf306152dc29bf83093), ((Nat.shiftLeft 1 21087)), 0, 0, ((Nat.shiftLeft 1 21087)), 0, 0, ((Nat.shiftLeft 1 18995) ||| (Nat.shiftLeft 1 21087)), 0, 0, ((Nat.shiftLeft 1 18995)), 0, 0, ((Nat.shiftLeft 1 18995)), (decodePositions 4 0xf9a41250c22d90366b)], [⟨(some 3), 9982, 14, true, 1291⟩, ⟨(some 4), 6615, 0, false, 6615⟩, ⟨(some 7), 26010, 8, false, 17882⟩], 0x200400000000200000002000000080000000040801000000008000000000000000⟩,
    0⟩,
  ⟨⟨5897, 0, []⟩,
    ⟨5897, rawLanesWithFallback 5897 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24887) ||| (Nat.shiftLeft 1 38025)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36469, 2, true, 9286⟩, ⟨(some 9), 7397, 0, false, 7397⟩], 0xc0000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5903, 0, []⟩,
    ⟨5903, rawLanesWithFallback 5903 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21271)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21271)), ((Nat.shiftLeft 1 19303)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19303)), 0], [⟨(some 2), 8726, 9, false, 883⟩, ⟨(some 4), 7094, 8, true, 5854⟩], 0x80000000000000000000002010000000000000000000000000001000000000⟩,
    0⟩,
  ⟨⟨5924, 0, []⟩,
    ⟨5924, rawLanesWithFallback 5924 0 #v[0, (decodePositions 4 0x105d214d2427638001f), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31) ||| (Nat.shiftLeft 1 20167)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5976, 8, false, 33⟩, ⟨(some 1), 10124, 11, false, 1820⟩], 0xc00000000000000000000000000000000000003000⟩,
    0⟩,
  ⟨⟨5996, 0, []⟩,
    ⟨5996, rawLanesWithFallback 5996 0 #v[((Nat.shiftLeft 1 21341) ||| (Nat.shiftLeft 1 21547)), ((Nat.shiftLeft 1 31) ||| (Nat.shiftLeft 1 20167)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21347)), ((Nat.shiftLeft 1 21341) ||| (Nat.shiftLeft 1 21547)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf91213b1c18708001f)], [⟨(some 0), 5904, 9, true, 33⟩, ⟨(some 2), 8657, 13, false, 165⟩, ⟨(some 4), 7169, 0, false, 7169⟩, ⟨(some 5), 939, 10, true, 299⟩, ⟨(some 7), 26157, 1, true, 6405⟩], 0x204000000000000000000000000000000000000000000400800000000000005040⟩,
    0⟩,
  ⟨⟨6040, 0, []⟩,
    ⟨6040, rawLanesWithFallback 6040 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xfc0c183b41c23011b6), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x135a0252243f0303846)], [⟨(some 2), 8973, 14, false, 6113⟩, ⟨(some 7), 26345, 1, false, 11733⟩], 0x200000000000000000000001000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6051, 0, []⟩,
    ⟨6051, rawLanesWithFallback 6051 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36708)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20289))], [⟨(some 0), 6451, 3, true, 2121⟩, ⟨(some 8), 36261, 1, true, 1197⟩], 0x4000000000000010000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6113, 0, []⟩,
    ⟨6113, rawLanesWithFallback 6113 0 #v[0, 0, (decodePositions 4 0x13a6823334293e05201), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6390, 5, true, 2587⟩, ⟨(some 1), 10430, 11, false, 1978⟩, ⟨(some 8), 36276, 3, false, 1891⟩, ⟨(some 9), 7301, 13, false, 3094⟩], 0x181800000⟩,
    0⟩
]

theorem mdmlmPhaseRows5_2_checked : mdmlmPhaseRows5_2.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_2_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_2 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
