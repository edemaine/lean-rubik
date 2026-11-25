module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_4 : List RawMixedReplayRow := [
  ⟨⟨8143, 0, []⟩,
    ⟨8143, rawLanesWithFallback 8143 0 #v[((Nat.shiftLeft 1 24232)), 0, 0, ((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24232)), ((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24232)), 0], [⟨none, 8143, 0, false, 8143⟩], 0x4000000000000000000000400800000000000000000000000000200000001⟩,
    0⟩,
  ⟨⟨8152, 0, []⟩,
    ⟨8152, rawLanesWithFallback 8152 0 #v[0, ((Nat.shiftLeft 1 510) ||| (Nat.shiftLeft 1 38166) ||| (Nat.shiftLeft 1 38681)), ((Nat.shiftLeft 1 24233) ||| (Nat.shiftLeft 1 38681) ||| (Nat.shiftLeft 1 38685)), 0, ((Nat.shiftLeft 1 24233)), 0, ((Nat.shiftLeft 1 24233)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1944) ||| (Nat.shiftLeft 1 38208) ||| (Nat.shiftLeft 1 38685)), 0, 0, ((Nat.shiftLeft 1 24233) ||| (Nat.shiftLeft 1 38681) ||| (Nat.shiftLeft 1 38685)), 0, 0, 0, 0, 0, (decodePositions 5 0x971d12e32254582f54801fe), 0, (decodePositions 5 0x971d12e32255002f5480798)], [⟨(some 0), 8791, 0, false, 8791⟩, ⟨(some 1), 13068, 2, false, 5176⟩, ⟨(some 2), 7941, 1, true, 165⟩, ⟨(some 3), 8488, 2, false, 6987⟩, ⟨(some 4), 8613, 2, false, 6405⟩, ⟨(some 5), 233, 11, true, 165⟩, ⟨(some 7), 27593, 15, false, 6405⟩, ⟨(some 8), 37092, 1, false, 13708⟩], 0x404001900000000000000040c00000200000000000000000800001000081825000⟩,
    0⟩,
  ⟨⟨8204, 0, []⟩,
    ⟨8204, rawLanesWithFallback 8204 0 #v[0, ((Nat.shiftLeft 1 177) ||| (Nat.shiftLeft 1 28089)), 0, 0, ((Nat.shiftLeft 1 24063)), 0, ((Nat.shiftLeft 1 24063)), ((Nat.shiftLeft 1 24061) ||| (Nat.shiftLeft 1 32931)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16012) ||| (Nat.shiftLeft 1 16044)), 0, 0, 0, ((Nat.shiftLeft 1 24061) ||| (Nat.shiftLeft 1 32931)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9336, 8, false, 343⟩, ⟨(some 2), 8249, 2, false, 7169⟩, ⟨(some 3), 8261, 2, false, 5996⟩, ⟨(some 4), 8174, 15, false, 165⟩, ⟨(some 5), 429, 11, false, 165⟩, ⟨(some 7), 27789, 1, false, 7169⟩, ⟨(some 8), 36987, 13, true, 6814⟩], 0x800000000220000000000002000400000800000021000⟩,
    0⟩,
  ⟨⟨8479, 0, []⟩,
    ⟨8479, rawLanesWithFallback 8479 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24424)), 0, 0, ((Nat.shiftLeft 1 24424)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 22879, 1, false, 8143⟩], 0x800000004000000000000000⟩,
    0⟩,
  ⟨⟨8598, 0, []⟩,
    ⟨8598, rawLanesWithFallback 8598 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23896)), 0, 0, ((Nat.shiftLeft 1 23896)), 0, 0, 0, (decodePositions 5 0x97af12a4e202502f0882edf), 0, ((Nat.shiftLeft 1 23896)), 0], [⟨(some 0), 8945, 10, true, 6405⟩, ⟨(some 2), 8143, 0, false, 8143⟩, ⟨(some 7), 28032, 0, false, 28032⟩, ⟨(some 8), 36935, 8, true, 6405⟩], 0x20002020000000010000000004000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨8819, 0, []⟩,
    ⟨8819, rawLanesWithFallback 8819 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14860)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14860) ||| (Nat.shiftLeft 1 24620)), 0, 0, ((Nat.shiftLeft 1 14860)), 0, 0, 0, 0], [⟨(some 2), 9420, 7, true, 1820⟩, ⟨(some 7), 28949, 13, false, 9286⟩], 0x2000000000800000000000000000000000000000400000000000000⟩,
    0⟩,
  ⟨⟨8929, 0, []⟩,
    ⟨8929, rawLanesWithFallback 8929 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24620)), 0, ((Nat.shiftLeft 1 5684) ||| (Nat.shiftLeft 1 24620)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5684)), 0, (decodePositions 12 0x12984247c841bf861020c1f6157081cd10325205f040bdec175f82e62), 0, 0, ((Nat.shiftLeft 1 24620)), 0, 0, ((Nat.shiftLeft 1 5684)), 0], [⟨(some 0), 8613, 2, false, 6405⟩, ⟨(some 1), 13983, 6, false, 6405⟩, ⟨(some 2), 9662, 11, true, 9286⟩, ⟨(some 4), 6058, 14, false, 1197⟩, ⟨(some 8), 39120, 12, false, 3978⟩, ⟨(some 9), 5089, 4, false, 3378⟩], 0x800000000400000606000010000000000000000000c0000400000000000000⟩,
    0⟩,
  ⟨⟨9055, 0, []⟩,
    ⟨9055, rawLanesWithFallback 9055 0 #v[0, 0, 0, ((Nat.shiftLeft 1 25028)), 0, ((Nat.shiftLeft 1 25028)), 0, 0, ((Nat.shiftLeft 1 29444)), 0, ((Nat.shiftLeft 1 29444)), 0, 0, ((Nat.shiftLeft 1 25028)), ((Nat.shiftLeft 1 29444)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25028)), 0, 0, ((Nat.shiftLeft 1 29444)), 0], [⟨(some 0), 8488, 2, false, 6987⟩, ⟨(some 1), 14119, 4, false, 6987⟩, ⟨(some 2), 9798, 8, true, 9294⟩, ⟨(some 4), 6142, 1, true, 883⟩], 0x80000000040000000000001010000000010000080000000400000400000000⟩,
    0⟩,
  ⟨⟨9066, 0, []⟩,
    ⟨9066, rawLanesWithFallback 9066 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xc14e132ac222704205), 0, 0, 0, (decodePositions 4 0x12284208b42b2d807b9), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8474, 4, true, 946⟩, ⟨(some 1), 14130, 11, true, 12866⟩, ⟨(some 8), 39013, 3, true, 1111⟩, ⟨(some 9), 5446, 5, true, 1111⟩], 0xc0c00000000c0c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨9286, 0, []⟩,
    ⟨9286, rawLanesWithFallback 9286 0 #v[((Nat.shiftLeft 1 5249) ||| (Nat.shiftLeft 1 24812)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5249) ||| (Nat.shiftLeft 1 24812)), 0, 0, ((Nat.shiftLeft 1 5249)), 0, 0, 0, ((Nat.shiftLeft 1 5249)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8261, 2, false, 5996⟩, ⟨(some 1), 14320, 9, false, 12928⟩], 0x10000000000100000000c0000000000000000006⟩,
    0⟩,
  ⟨⟨9294, 0, []⟩,
    ⟨9294, rawLanesWithFallback 9294 0 #v[((Nat.shiftLeft 1 24765) ||| (Nat.shiftLeft 1 29009)), 0, 0, ((Nat.shiftLeft 1 24765)), 0, ((Nat.shiftLeft 1 29009)), 0, 0, ((Nat.shiftLeft 1 24765)), 0, ((Nat.shiftLeft 1 29009)), 0, 0, ((Nat.shiftLeft 1 29009)), ((Nat.shiftLeft 1 29009)), 0, 0, (decodePositions 4 0x1315a2084838a706b75), 0, ((Nat.shiftLeft 1 24765)), 0, (decodePositions 4 0x129f6224f8305d85b10), ((Nat.shiftLeft 1 24765)), 0], [⟨none, 9294, 0, false, 9294⟩, ⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩, ⟨(some 3), 6542, 6, false, 1291⟩, ⟨(some 6), 24386, 10, false, 9294⟩, ⟨(some 8), 39367, 1, false, 1111⟩, ⟨(some 9), 5698, 5, false, 1111⟩], 0x203010000020030200000001040000000004000100000000800000400000006⟩,
    0⟩,
  ⟨⟨9535, 0, []⟩,
    ⟨9535, rawLanesWithFallback 9535 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14132) ||| (Nat.shiftLeft 1 21956)), 0, 0, ((Nat.shiftLeft 1 14132) ||| (Nat.shiftLeft 1 21956)), 0, ((Nat.shiftLeft 1 14132) ||| (Nat.shiftLeft 1 21956)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14132) ||| (Nat.shiftLeft 1 21956)), 0, 0, 0, 0], [⟨(some 2), 6542, 6, false, 1291⟩, ⟨(some 4), 9294, 0, false, 9294⟩, ⟨(some 5), 4555, 10, false, 1291⟩, ⟨(some 7), 29665, 9, false, 9294⟩], 0x2400000000000000000000000480000480000002400000000000000⟩,
    0⟩,
  ⟨⟨9639, 0, []⟩,
    ⟨9639, rawLanesWithFallback 9639 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21924)), 0, ((Nat.shiftLeft 1 37372)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21924)), 0, 0, (decodePositions 4 0x123d61f77c34e7855bb), 0, 0, ((Nat.shiftLeft 1 37372)), 0, 0, 0, 0], [⟨(some 0), 7907, 0, false, 7907⟩, ⟨(some 1), 14751, 10, false, 11733⟩, ⟨(some 2), 6814, 0, false, 6814⟩, ⟨(some 4), 8884, 15, false, 1820⟩, ⟨(some 8), 35557, 2, true, 165⟩, ⟨(some 9), 9406, 7, true, 165⟩], 0x400000000600000200000000000000000000010000001000000000⟩,
    0⟩,
  ⟨⟨11536, 0, []⟩,
    ⟨11536, rawLanesWithFallback 11536 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x12e3220f943a4e86161), 0, (decodePositions 10 0x4e5a0973c12e00256904a9c09461117b020f94107a00d48), 0, 0, 0, (decodePositions 10 0x3a2e074500e8281cea038f286ef40c7701858412ea01228), 0, (decodePositions 4 0x12e3a20f943a4e871e5), 0, 0, 0, (decodePositions 4 0x12e32251843a4c86161), 0, (decodePositions 4 0x12e3a251843a4c871e5)], [⟨(some 0), 11527, 3, false, 5176⟩, ⟨(some 1), 5176, 0, false, 5176⟩, ⟨(some 2), 31533, 1, false, 11705⟩, ⟨(some 4), 19677, 9, false, 11705⟩, ⟨(some 5), 11801, 8, false, 11705⟩, ⟨(some 7), 11705, 0, false, 11705⟩, ⟨(some 8), 13068, 2, false, 5176⟩, ⟨(some 9), 22084, 4, false, 5176⟩], 0x40c003010000000030200009000000000240002030000000000000000000000000⟩,
    0⟩,
  ⟨⟨11705, 0, []⟩,
    ⟨11705, rawLanesWithFallback 11705 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 7 0x271fc4bd5897a612efe2555c41bf020bf), 0, 0, 0, (decodePositions 12 0x1135a1d8703af1075db0eb621d03039c48729a0d81019404310981371), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 11705, 0, false, 11705⟩, ⟨(some 0), 11718, 6, true, 1978⟩, ⟨(some 1), 5105, 7, true, 1978⟩, ⟨(some 2), 31026, 8, false, 19682⟩, ⟨(some 6), 11801, 8, false, 11705⟩, ⟨(some 8), 13573, 1, true, 1978⟩, ⟨(some 9), 21772, 5, true, 1978⟩], 0xd1c00000000012000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨11733, 0, []⟩,
    ⟨11733, rawLanesWithFallback 11733 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3423) ||| (Nat.shiftLeft 1 10527) ||| (Nat.shiftLeft 1 33615)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xe5701bdc02444042d0)], [⟨none, 11733, 0, false, 11733⟩, ⟨(some 0), 11689, 4, false, 1978⟩, ⟨(some 1), 5133, 7, false, 1978⟩, ⟨(some 8), 13643, 2, false, 7911⟩], 0x40c000000000000000000000000000000000000008000000000000000000000000⟩,
    0⟩,
  ⟨⟨11920, 0, []⟩,
    ⟨11920, rawLanesWithFallback 11920 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x13204259684b270964a12c92258004aac093f61161020ac42e5900c78), 0, 0, 0, (decodePositions 10 0x44410754e0ea921d4c039b4072f10da64191a030db012d8), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 12103, 3, false, 5441⟩, ⟨(some 1), 5441, 0, false, 5441⟩, ⟨(some 2), 31367, 8, false, 19833⟩, ⟨(some 4), 19833, 0, false, 19833⟩, ⟨(some 8), 13117, 2, false, 5441⟩, ⟨(some 9), 22013, 4, false, 5441⟩], 0xc1000000000c4c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨12308, 0, []⟩,
    ⟨12308, rawLanesWithFallback 12308 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23967) ||| (Nat.shiftLeft 1 28383)), ((Nat.shiftLeft 1 23967)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28383)), 0, ((Nat.shiftLeft 1 23967) ||| (Nat.shiftLeft 1 28383)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 17461, 9, true, 6814⟩, ⟨(some 5), 13268, 12, true, 6814⟩], 0x2000010000000000000000200800000000000000000000⟩,
    0⟩,
  ⟨⟨12316, 0, []⟩,
    ⟨12316, rawLanesWithFallback 12316 0 #v[0, 0, 0, ((Nat.shiftLeft 1 9568)), 0, ((Nat.shiftLeft 1 28360)), 0, 0, ((Nat.shiftLeft 1 9568)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28360)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 4), 17403, 9, true, 5854⟩], 0x2000000000000000200000001000001000000000⟩,
    0⟩,
  ⟨⟨12329, 0, []⟩,
    ⟨12329, rawLanesWithFallback 12329 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26641) ||| (Nat.shiftLeft 1 29807)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26641) ||| (Nat.shiftLeft 1 29873)), 0, 0], [⟨(some 0), 14454, 14, false, 1820⟩, ⟨(some 1), 7397, 0, false, 7397⟩], 0x10000000000000000000000000000000030000000000000000000000000⟩,
    0⟩,
  ⟨⟨12866, 0, []⟩,
    ⟨12866, rawLanesWithFallback 12866 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26069) ||| (Nat.shiftLeft 1 26675)), ((Nat.shiftLeft 1 26075)), 0, 0, 0, ((Nat.shiftLeft 1 28479)), 0, ((Nat.shiftLeft 1 26075) ||| (Nat.shiftLeft 1 28479)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25599) ||| (Nat.shiftLeft 1 28477))], [⟨(some 0), 14754, 12, false, 1138⟩, ⟨(some 1), 7898, 10, true, 7729⟩, ⟨(some 2), 32549, 13, false, 6814⟩, ⟨(some 3), 37478, 13, false, 1891⟩, ⟨(some 6), 10707, 11, false, 1891⟩], 0xc000000000000000000800004000000000200030000000000000000000000000⟩,
    0⟩,
  ⟨⟨12928, 0, []⟩,
    ⟨12928, rawLanesWithFallback 12928 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28096) ||| (Nat.shiftLeft 1 28204)), 0, (decodePositions 4 0x11610202c434ac80c78), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28096) ||| (Nat.shiftLeft 1 28204)), 0, 0, 0, 0, (decodePositions 4 0x1161021b3c377880c78), 0, 0], [⟨(some 0), 14695, 9, false, 9286⟩, ⟨(some 2), 32637, 15, false, 7169⟩, ⟨(some 4), 17853, 13, true, 6405⟩, ⟨(some 5), 13647, 12, true, 6405⟩, ⟨(some 7), 11489, 11, false, 7169⟩, ⟨(some 8), 12559, 9, true, 7397⟩], 0x1200000000000000800000000000000000110002000000000000000000000⟩,
    0⟩,
  ⟨⟨13708, 0, []⟩,
    ⟨13708, rawLanesWithFallback 13708 0 #v[0, 0, 0, 0, 0, 0, 0, (decodePositions 6 0x40960749c0e91e1cf502f4f814ec), 0, 0, ((Nat.shiftLeft 1 29852)), 0, 0, ((Nat.shiftLeft 1 33068)), 0, 0, (decodePositions 6 0x40960749c0e91e1cf502f4f814ec), 0, 0, ((Nat.shiftLeft 1 29852)), 0, 0, ((Nat.shiftLeft 1 33068)), 0], [⟨none, 13708, 0, false, 13708⟩, ⟨(some 2), 35079, 9, false, 13979⟩, ⟨(some 3), 37360, 2, false, 14128⟩], 0x4000000020000001900000000800000004000000320000000000000000000⟩,
    0⟩,
  ⟨⟨13979, 0, []⟩,
    ⟨13979, rawLanesWithFallback 13979 0 #v[((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 29660)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x101281d4903a8e05e0c), 0, 0, ((Nat.shiftLeft 1 29660) ||| (Nat.shiftLeft 1 29980)), 0, 0, ((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 32916)), 0, 0, (decodePositions 6 0x4bd78752f0e7b81cd640b26001d1), 0, 0, ((Nat.shiftLeft 1 29660) ||| (Nat.shiftLeft 1 29980)), 0, 0, ((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 32916)), 0], [⟨(some 0), 13647, 12, true, 6405⟩, ⟨(some 1), 8945, 10, true, 6405⟩, ⟨(some 2), 34848, 2, false, 15860⟩, ⟨(some 4), 16148, 0, false, 16148⟩, ⟨(some 5), 14128, 0, false, 14128⟩, ⟨(some 7), 13708, 0, false, 13708⟩, ⟨(some 8), 13928, 6, false, 165⟩, ⟨(some 9), 22378, 7, false, 165⟩], 0xc00000002040000014a00000280000000410000002c0000000000000000000a⟩,
    0⟩,
  ⟨⟨14128, 0, []⟩,
    ⟨14128, rawLanesWithFallback 14128 0 #v[0, 0, 0, ((Nat.shiftLeft 1 30044)), 0, ((Nat.shiftLeft 1 32863)), 0, 0, ((Nat.shiftLeft 1 32863)), 0, ((Nat.shiftLeft 1 30031) ||| (Nat.shiftLeft 1 30044)), 0, 0, ((Nat.shiftLeft 1 32863)), ((Nat.shiftLeft 1 30044)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30031) ||| (Nat.shiftLeft 1 30044)), 0, 0, ((Nat.shiftLeft 1 32863)), 0], [⟨(some 0), 13495, 12, true, 6987⟩, ⟨(some 1), 9064, 10, true, 6987⟩, ⟨(some 6), 13708, 0, false, 13708⟩, ⟨(some 8), 13904, 1, true, 6987⟩, ⟨(some 9), 22709, 0, true, 6987⟩], 0x800000001040000000000001200000000210004000000010000000400000000⟩,
    0⟩,
  ⟨⟨15860, 0, []⟩,
    ⟨15860, rawLanesWithFallback 15860 0 #v[((Nat.shiftLeft 1 15856)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 5 0x7fcf0bd9e101bc1fd783df0), 0, 0, 0, 0, 0, 0, 0], [⟨none, 15860, 0, false, 15860⟩, ⟨(some 2), 14249, 10, false, 13979⟩, ⟨(some 3), 35252, 1, false, 16148⟩], 0x1900000000000000000000000020000000000000000001⟩,
    0⟩,
  ⟨⟨16148, 0, []⟩,
    ⟨16148, rawLanesWithFallback 16148 0 #v[(decodePositions 4 0x7cc80f97009dc80081), ((Nat.shiftLeft 1 9) ||| (Nat.shiftLeft 1 5169)), 0, 0, ((Nat.shiftLeft 1 15960) ||| (Nat.shiftLeft 1 15976)), 0, ((Nat.shiftLeft 1 9) ||| (Nat.shiftLeft 1 5169)), ((Nat.shiftLeft 1 11649) ||| (Nat.shiftLeft 1 16316) ||| (Nat.shiftLeft 1 16508)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15960) ||| (Nat.shiftLeft 1 15976)), 0, 0, 0, ((Nat.shiftLeft 1 16316) ||| (Nat.shiftLeft 1 16508)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 16512, 3, false, 308⟩, ⟨(some 2), 13979, 0, false, 13979⟩, ⟨(some 3), 34848, 2, false, 15860⟩, ⟨(some 6), 15860, 0, false, 15860⟩, ⟨(some 8), 26162, 6, false, 308⟩], 0x1000000000200000000000001100080020000000001292⟩,
    0⟩,
  ⟨⟨16532, 0, []⟩,
    ⟨16532, rawLanesWithFallback 16532 0 #v[((Nat.shiftLeft 1 131) ||| (Nat.shiftLeft 1 5051)), ((Nat.shiftLeft 1 11)), ((Nat.shiftLeft 1 15855)), 0, 0, 0, ((Nat.shiftLeft 1 11)), ((Nat.shiftLeft 1 6611) ||| (Nat.shiftLeft 1 10931)), 0, 0, 0, ((Nat.shiftLeft 1 5171)), 0, 0, 0, ((Nat.shiftLeft 1 5171)), 0, ((Nat.shiftLeft 1 15842) ||| (Nat.shiftLeft 1 15855) ||| (Nat.shiftLeft 1 15858)), ((Nat.shiftLeft 1 15855)), 0, (decodePositions 8 0x7cd40f99c1f2d03b1f05b140b61c16bd002df), ((Nat.shiftLeft 1 15842) ||| (Nat.shiftLeft 1 15855) ||| (Nat.shiftLeft 1 15858)), 0, 0], [⟨(some 0), 16128, 5, true, 308⟩, ⟨(some 1), 692, 0, true, 308⟩, ⟨(some 3), 34580, 1, false, 308⟩, ⟨(some 6), 16512, 3, false, 308⟩, ⟨(some 8), 26010, 8, false, 17882⟩], 0x402060008000800040000000000400000000004000080000000080001006⟩,
    0⟩,
  ⟨⟨17612, 0, []⟩,
    ⟨17612, rawLanesWithFallback 17612 0 #v[((Nat.shiftLeft 1 16684) ||| (Nat.shiftLeft 1 16692)), ((Nat.shiftLeft 1 16696)), 0, 0, ((Nat.shiftLeft 1 16680)), 0, ((Nat.shiftLeft 1 16696)), 0, 0, (decodePositions 15 0x218c43fd085f010b0e21367c248f8434f0851e0b41816808276002dfe01680000300001), 0, 0, ((Nat.shiftLeft 1 16680)), 0, 0, 0, ((Nat.shiftLeft 1 16684) ||| (Nat.shiftLeft 1 16692)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 20088, 5, false, 2252⟩, ⟨(some 2), 12599, 9, false, 6405⟩, ⟨(some 3), 32642, 6, true, 308⟩, ⟨(some 4), 37721, 1, false, 6405⟩, ⟨(some 5), 18215, 3, false, 6405⟩, ⟨(some 7), 17013, 11, false, 6405⟩, ⟨(some 8), 28032, 0, false, 28032⟩, ⟨(some 9), 15860, 0, false, 15860⟩], 0x1000000000010000003bd0000000200040000000010010⟩,
    0⟩,
  ⟨⟨17730, 0, []⟩,
    ⟨17730, rawLanesWithFallback 17730 0 #v[0, 0, 0, ((Nat.shiftLeft 1 18569)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17033)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 37861, 1, false, 9286⟩, ⟨(some 5), 18451, 2, false, 9286⟩], 0x400000000000004000000000⟩,
    0⟩,
  ⟨⟨17882, 0, []⟩,
    ⟨17882, rawLanesWithFallback 17882 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10211)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1575) ||| (Nat.shiftLeft 1 16575))], [⟨none, 17882, 0, false, 17882⟩], 0x2000000000000000000000000000000000000008000000000000000000000000⟩,
    0⟩,
  ⟨⟨19833, 0, []⟩,
    ⟨19833, rawLanesWithFallback 19833 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 13 0x7ccf06cd20c25c17d402e4505c840b900171d82e2d056de0a2840d47806e1), 0, 0, 0, (decodePositions 16 0xf32814e1c24a7845bc085781017820128400307fdc0ffac1ff303fdd07eec0f47c0c46004df), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 19833, 0, false, 19833⟩, ⟨(some 0), 17868, 12, false, 2587⟩, ⟨(some 1), 4724, 10, false, 2587⟩, ⟨(some 3), 31367, 8, false, 19833⟩, ⟨(some 6), 19677, 9, false, 11705⟩, ⟨(some 7), 19682, 0, false, 19682⟩, ⟨(some 8), 25347, 11, false, 2587⟩, ⟨(some 9), 19849, 8, false, 2587⟩], 0xe2c00000000302000000000000000000000000000000⟩,
    0⟩
]

theorem mdmlmPhaseRows5_4_checked : mdmlmPhaseRows5_4.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_4_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_4 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
