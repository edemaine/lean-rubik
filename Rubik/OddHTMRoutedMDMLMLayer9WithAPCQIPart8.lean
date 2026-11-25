module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_8 : List RawMixedReplayRow := [
  ⟨⟨1034, 0, []⟩,
    ⟨1034, rawLanesWithFallback 1034 0 #v[((Nat.shiftLeft 1 3107) ||| (Nat.shiftLeft 1 11417) ||| (Nat.shiftLeft 1 34406)), 0, ((Nat.shiftLeft 1 10686) ||| (Nat.shiftLeft 1 20479) ||| (Nat.shiftLeft 1 28454)), 0, ((Nat.shiftLeft 1 10686) ||| (Nat.shiftLeft 1 33674)), (decodePositions 5 0x8b711101a127d81a7d00bbd), 0, (decodePositions 6 0x2ba884f67098fa1060c1eb383c62), (decodePositions 11 0x2370c404e07e970e4ea1bce029fc84f670760a08f8c0eb5814dc), ((Nat.shiftLeft 1 10686)), 0, ((Nat.shiftLeft 1 20971)), ((Nat.shiftLeft 1 33674)), (decodePositions 8 0x127f02236027b3849f60665e08f8c0a6500bbd), 0, (decodePositions 4 0x9ffe0f74814df012af), (decodePositions 5 0x4c7d083060fbd41f4a82da6), 0, 0, 0, (decodePositions 11 0x219982ba884f6707dea0fa541eb383c6206ef60b698164c82b63), ((Nat.shiftLeft 1 33674)), (decodePositions 8 0x127f022dc4446c07e970760a06db80a6e014ca), 0], [⟨(some 0), 1386, 0, false, 1386⟩, ⟨(some 1), 15434, 9, false, 1386⟩, ⟨(some 2), 3950, 10, true, 1111⟩, ⟨(some 3), 4580, 10, true, 1386⟩, ⟨(some 4), 1709, 10, true, 1312⟩, ⟨(some 5), 21314, 6, true, 1111⟩, ⟨(some 6), 25994, 4, true, 1386⟩, ⟨(some 7), 5840, 6, true, 1312⟩, ⟨(some 8), 1050, 0, false, 1050⟩, ⟨(some 9), 32474, 9, false, 1050⟩], 0x1610026040000000040000c0011c010800000026c0c080000e01400001800400⟩,
    0⟩,
  ⟨⟨1039, 0, []⟩,
    ⟨1039, rawLanesWithFallback 1039 0 #v[((Nat.shiftLeft 1 29582)), 0, ((Nat.shiftLeft 1 2349)), ((Nat.shiftLeft 1 28778)), 0, (decodePositions 7 0x239a83fc7078d80e0d40f66c046180404), ((Nat.shiftLeft 1 2349)), ((Nat.shiftLeft 1 29582)), (decodePositions 6 0x47350738e0e0d416af41ecd80404), 0, 0, 0, 0, ((Nat.shiftLeft 1 2243)), ((Nat.shiftLeft 1 2243) ||| (Nat.shiftLeft 1 28778)), 0, ((Nat.shiftLeft 1 29582)), 0, ((Nat.shiftLeft 1 34446)), ((Nat.shiftLeft 1 2243)), ((Nat.shiftLeft 1 11109) ||| (Nat.shiftLeft 1 29582) ||| (Nat.shiftLeft 1 38343)), ((Nat.shiftLeft 1 34536)), ((Nat.shiftLeft 1 2243)), 0], [⟨(some 0), 1384, 0, false, 1384⟩, ⟨(some 3), 4571, 10, true, 946⟩, ⟨(some 4), 1710, 9, true, 182⟩, ⟨(some 5), 21319, 9, true, 7659⟩, ⟨(some 6), 25999, 4, false, 7729⟩, ⟨(some 8), 1048, 0, false, 1048⟩, ⟨(some 9), 32479, 13, false, 1039⟩], 0x202004020400080020000018008000000000002a24000081900004000800400⟩,
    0⟩,
  ⟨⟨1043, 0, []⟩,
    ⟨1043, rawLanesWithFallback 1043 0 #v[0, ((Nat.shiftLeft 1 35174)), 0, 0, ((Nat.shiftLeft 1 26185) ||| (Nat.shiftLeft 1 30509)), 0, ((Nat.shiftLeft 1 1395) ||| (Nat.shiftLeft 1 1397) ||| (Nat.shiftLeft 1 4493)), 0, 0, ((Nat.shiftLeft 1 1397) ||| (Nat.shiftLeft 1 29753)), 0, (decodePositions 4 0xccc818da415a9024c3), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2362) ||| (Nat.shiftLeft 1 9411) ||| (Nat.shiftLeft 1 35174)), ((Nat.shiftLeft 1 1397) ||| (Nat.shiftLeft 1 2362)), 0, 0, ((Nat.shiftLeft 1 1395) ||| (Nat.shiftLeft 1 9411)), 0, 0], [⟨(some 0), 1383, 0, false, 1383⟩, ⟨(some 1), 15443, 11, false, 1383⟩, ⟨(some 8), 1047, 10, true, 1043⟩, ⟨(some 9), 32483, 7, true, 1043⟩], 0x10100000000a010000000000000000c000010000008080000600000200000⟩,
    0⟩,
  ⟨⟨1048, 0, []⟩,
    ⟨1048, rawLanesWithFallback 1048 0 #v[((Nat.shiftLeft 1 26570)), 0, 0, 0, ((Nat.shiftLeft 1 15079)), (decodePositions 4 0x138941fe4c163880517), 0, ((Nat.shiftLeft 1 23080)), ((Nat.shiftLeft 1 4370)), ((Nat.shiftLeft 1 38870)), 0, 0, ((Nat.shiftLeft 1 38258)), 0, 0, 0, ((Nat.shiftLeft 1 6785)), ((Nat.shiftLeft 1 29583) ||| (Nat.shiftLeft 1 38258)), 0, 0, 0, ((Nat.shiftLeft 1 38870)), 0, ((Nat.shiftLeft 1 30122) ||| (Nat.shiftLeft 1 38258))], [⟨(some 0), 1375, 0, false, 1375⟩, ⟨(some 2), 3940, 10, false, 747⟩, ⟨(some 3), 4575, 10, true, 1138⟩, ⟨(some 6), 26008, 8, true, 12866⟩, ⟨(some 8), 1039, 0, false, 1039⟩, ⟨(some 9), 32488, 13, false, 1048⟩], 0x24000040000000030000200000000080000000080800040020900200000000200⟩,
    0⟩,
  ⟨⟨1049, 0, []⟩,
    ⟨1049, rawLanesWithFallback 1049 0 #v[((Nat.shiftLeft 1 413)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 413)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1724, 10, true, 1267⟩, ⟨(some 5), 21329, 10, false, 9035⟩], 0x10000000000000000000000000000000000000020⟩,
    0⟩,
  ⟨⟨1050, 0, []⟩,
    ⟨1050, rawLanesWithFallback 1050 0 #v[0, 0, 0, (decodePositions 6 0x2d5903e6402e7804ee408c9800d8), ((Nat.shiftLeft 1 1186) ||| (Nat.shiftLeft 1 30454)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1186)), 0, 0, ((Nat.shiftLeft 1 1186)), 0, (decodePositions 5 0x88280f38013f7c0b9e01193), ((Nat.shiftLeft 1 30454)), 0, 0, ((Nat.shiftLeft 1 30454)), 0, 0, ((Nat.shiftLeft 1 1195) ||| (Nat.shiftLeft 1 3778)), 0, ((Nat.shiftLeft 1 1186) ||| (Nat.shiftLeft 1 30454))], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩, ⟨(some 2), 3955, 10, true, 883⟩, ⟨(some 3), 4560, 10, false, 738⟩, ⟨(some 6), 26010, 8, false, 17882⟩, ⟨(some 7), 5854, 0, false, 5854⟩, ⟨(some 8), 1034, 0, false, 1034⟩, ⟨(some 9), 32490, 3, false, 1034⟩], 0x110001010000004000000001100800010000000400000000000001080c00000000⟩,
    0⟩,
  ⟨⟨1067, 0, []⟩,
    ⟨1067, rawLanesWithFallback 1067 0 #v[0, 0, 0, ((Nat.shiftLeft 1 219)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1359, 0, false, 1359⟩], 0x400000000⟩,
    0⟩,
  ⟨⟨1093, 0, []⟩,
    ⟨1093, rawLanesWithFallback 1093 0 #v[((Nat.shiftLeft 1 17046)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17046)), 0, 0, 0, ((Nat.shiftLeft 1 1097) ||| (Nat.shiftLeft 1 1218) ||| (Nat.shiftLeft 1 15737)), 0, 0, ((Nat.shiftLeft 1 17046)), 0, 0, 0, ((Nat.shiftLeft 1 39130)), 0, 0, 0, 0, 0], [⟨(some 0), 1208, 6, false, 182⟩, ⟨(some 1), 15493, 11, true, 747⟩, ⟨(some 2), 4028, 0, true, 3092⟩, ⟨(some 3), 4769, 0, true, 3405⟩, ⟨(some 8), 905, 0, false, 905⟩], 0x800000000000200000002c000000000100000000000000000010⟩,
    0⟩,
  ⟨⟨1099, 0, []⟩,
    ⟨1099, rawLanesWithFallback 1099 0 #v[((Nat.shiftLeft 1 1213)), ((Nat.shiftLeft 1 1299)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7784)), 0, 0, 0, 0], [⟨(some 0), 1203, 4, true, 182⟩, ⟨(some 3), 4763, 10, false, 1151⟩, ⟨(some 4), 1912, 10, false, 1815⟩], 0x200000000000000000000000000000000000000000000000010002⟩,
    0⟩,
  ⟨⟨1106, 0, []⟩,
    ⟨1106, rawLanesWithFallback 1106 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34811)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4719, 10, false, 1845⟩], 0x800000000000000⟩,
    0⟩,
  ⟨⟨1111, 0, []⟩,
    ⟨1111, rawLanesWithFallback 1111 0 #v[((Nat.shiftLeft 1 2255)), 0, ((Nat.shiftLeft 1 688) ||| (Nat.shiftLeft 1 31778)), ((Nat.shiftLeft 1 2255)), ((Nat.shiftLeft 1 35858)), ((Nat.shiftLeft 1 1190)), 0, 0, ((Nat.shiftLeft 1 7687) ||| (Nat.shiftLeft 1 19525)), 0, ((Nat.shiftLeft 1 31187)), 0, 0, ((Nat.shiftLeft 1 34645) ||| (Nat.shiftLeft 1 36335)), ((Nat.shiftLeft 1 5438)), ((Nat.shiftLeft 1 31904)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36335)), 0, 0, 0], [⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 1), 15511, 11, false, 1111⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 4), 1828, 0, false, 1828⟩, ⟨(some 5), 20929, 9, false, 5378⟩, ⟨(some 6), 26329, 4, true, 1978⟩, ⟨(some 8), 883, 0, false, 883⟩], 0x400000000000040002028000000008000880000001000204001000020⟩,
    0⟩,
  ⟨⟨1120, 0, []⟩,
    ⟨1120, rawLanesWithFallback 1120 0 #v[((Nat.shiftLeft 1 29010)), 0, ((Nat.shiftLeft 1 1657)), (decodePositions 4 0x1137821f1009c180843), ((Nat.shiftLeft 1 7155)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14298) ||| (Nat.shiftLeft 1 34424)), (decodePositions 8 0x102c41fe20307f83f9205d64058c00639804de), 0, 0, ((Nat.shiftLeft 1 639)), 0, ((Nat.shiftLeft 1 6832) ||| (Nat.shiftLeft 1 37282)), ((Nat.shiftLeft 1 29010)), 0, 0, ((Nat.shiftLeft 1 347) ||| (Nat.shiftLeft 1 546) ||| (Nat.shiftLeft 1 37567)), 0, 0, 0, ((Nat.shiftLeft 1 4180) ||| (Nat.shiftLeft 1 14936) ||| (Nat.shiftLeft 1 34424))], [⟨(some 0), 1303, 0, false, 1303⟩, ⟨(some 1), 15520, 11, false, 1120⟩, ⟨(some 2), 4007, 10, true, 3767⟩, ⟨(some 3), 4704, 10, false, 3978⟩, ⟨(some 4), 1833, 10, false, 1193⟩, ⟨(some 6), 26345, 1, false, 11733⟩, ⟨(some 8), 878, 0, false, 878⟩], 0x100000000000080000020001000001000000018080000000000000200c08000200⟩,
    0⟩
]

private theorem apcqiReplayRows9_8_checked : apcqiReplayRows9_8.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_8_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_8 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
