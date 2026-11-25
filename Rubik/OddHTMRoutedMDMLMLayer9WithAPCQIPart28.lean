module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_28 : List RawMixedReplayRow := [
  ⟨⟨5997, 0, []⟩,
    ⟨5997, rawLanesWithFallback 5997 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12781) ||| (Nat.shiftLeft 1 31426)), ((Nat.shiftLeft 1 21352)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21352)), 0, 0, 0, 0, 0], [⟨(some 0), 5905, 3, false, 3023⟩, ⟨(some 1), 10197, 11, true, 1817⟩, ⟨(some 9), 7431, 15, false, 7167⟩], 0x1000000000000000040000c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6040, 0, []⟩,
    ⟨6040, rawLanesWithFallback 6040 0 #v[0, ((Nat.shiftLeft 1 72)), ((Nat.shiftLeft 1 72) ||| (Nat.shiftLeft 1 4330) ||| (Nat.shiftLeft 1 27014)), 0, ((Nat.shiftLeft 1 22424)), ((Nat.shiftLeft 1 39814)), 0, 0, ((Nat.shiftLeft 1 4352) ||| (Nat.shiftLeft 1 32359)), ((Nat.shiftLeft 1 72)), ((Nat.shiftLeft 1 32359) ||| (Nat.shiftLeft 1 39814)), ((Nat.shiftLeft 1 1557)), 0, ((Nat.shiftLeft 1 4352) ||| (Nat.shiftLeft 1 32359)), 0, ((Nat.shiftLeft 1 1557) ||| (Nat.shiftLeft 1 22424)), 0, 0, 0, ((Nat.shiftLeft 1 32359)), 0, ((Nat.shiftLeft 1 4327) ||| (Nat.shiftLeft 1 5934)), ((Nat.shiftLeft 1 39814)), (decodePositions 4 0x1326c230742af102c8f)], [⟨(some 0), 6463, 3, false, 5255⟩, ⟨(some 2), 8973, 14, false, 6113⟩, ⟨(some 3), 9718, 14, false, 1193⟩, ⟨(some 4), 6723, 9, true, 5821⟩, ⟨(some 5), 1120, 0, false, 1120⟩, ⟨(some 6), 20945, 10, false, 6797⟩, ⟨(some 7), 26345, 1, false, 11733⟩, ⟨(some 9), 7276, 13, false, 2356⟩], 0x204040a00000400000000001000008000010422000100000000802000128200000⟩,
    0⟩,
  ⟨⟨6051, 0, []⟩,
    ⟨6051, rawLanesWithFallback 6051 0 #v[((Nat.shiftLeft 1 2469) ||| (Nat.shiftLeft 1 7424)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12319)), ((Nat.shiftLeft 1 30613) ||| (Nat.shiftLeft 1 32049)), (decodePositions 4 0xaf4c1453c288f00d85), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2551))], [⟨(some 0), 6451, 3, true, 2121⟩, ⟨(some 1), 10377, 2, true, 1197⟩, ⟨(some 8), 36261, 1, true, 1197⟩, ⟨(some 9), 7263, 7, true, 2121⟩], 0x8000000000000020100640000000000000000000000000000000000000000006⟩,
    0⟩,
  ⟨⟨6071, 0, []⟩,
    ⟨6071, rawLanesWithFallback 6071 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21717)), 0, 0, 0, 0, 0], [⟨(some 0), 6436, 8, true, 2126⟩], 0x80000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6075, 0, []⟩,
    ⟨6075, rawLanesWithFallback 6075 0 #v[0, 0, 0, 0, (decodePositions 4 0x11b8c1b66830a682b81), 0, ((Nat.shiftLeft 1 36636)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36636)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16514)), 0, 0, 0, ((Nat.shiftLeft 1 22450)), 0, ((Nat.shiftLeft 1 11441))], [⟨(some 1), 10407, 2, true, 1917⟩, ⟨(some 4), 6748, 14, false, 952⟩, ⟨(some 8), 36331, 3, false, 3405⟩, ⟨(some 9), 7239, 13, false, 923⟩], 0x800000020000000001000000000000200000000000000008000020000000000000⟩,
    0⟩,
  ⟨⟨6082, 0, []⟩,
    ⟨6082, rawLanesWithFallback 6082 0 #v[((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 31349)), 0, 0, ((Nat.shiftLeft 1 31349)), 0, 0, ((Nat.shiftLeft 1 34710)), ((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 31349) ||| (Nat.shiftLeft 1 35071)), ((Nat.shiftLeft 1 35071)), 0, ((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 31349)), 0, 0, ((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 31349) ||| (Nat.shiftLeft 1 31903)), ((Nat.shiftLeft 1 31349)), 0, ((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 21029) ||| (Nat.shiftLeft 1 31349)), 0, ((Nat.shiftLeft 1 38145)), ((Nat.shiftLeft 1 31349) ||| (Nat.shiftLeft 1 31903)), ((Nat.shiftLeft 1 21004) ||| (Nat.shiftLeft 1 31349)), 0, ((Nat.shiftLeft 1 31349)), 0], [⟨(some 0), 6422, 0, false, 6422⟩, ⟨(some 1), 10403, 11, false, 2103⟩, ⟨(some 2), 8987, 14, false, 6359⟩, ⟨(some 3), 9606, 14, false, 1314⟩, ⟨(some 4), 6753, 8, false, 5915⟩, ⟨(some 5), 1162, 0, false, 1162⟩, ⟨(some 8), 36326, 2, true, 9747⟩], 0x40000200608000001000008030000000120000040180080000001000000020⟩,
    0⟩,
  ⟨⟨6093, 0, []⟩,
    ⟨6093, rawLanesWithFallback 6093 0 #v[((Nat.shiftLeft 1 25929)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21892)), 0, 0, 0, ((Nat.shiftLeft 1 25929)), 0, ((Nat.shiftLeft 1 25929)), 0, 0, 0, ((Nat.shiftLeft 1 25929)), 0, 0, 0], [⟨(some 3), 9603, 15, true, 1292⟩, ⟨(some 4), 6760, 0, false, 6760⟩, ⟨(some 6), 20972, 4, true, 9306⟩], 0x100000000002000004000000000200000000000000000000000000010⟩,
    0⟩,
  ⟨⟨6095, 0, []⟩,
    ⟨6095, rawLanesWithFallback 6095 0 #v[0, ((Nat.shiftLeft 1 21121)), 0, 0, 0, ((Nat.shiftLeft 1 783)), 0, ((Nat.shiftLeft 1 18848) ||| (Nat.shiftLeft 1 40029)), 0, ((Nat.shiftLeft 1 5823) ||| (Nat.shiftLeft 1 21121)), 0, 0, 0, 0, ((Nat.shiftLeft 1 783) ||| (Nat.shiftLeft 1 21049)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18848) ||| (Nat.shiftLeft 1 40029)), 0, 0, 0, 0], [⟨(some 3), 9605, 15, true, 1268⟩, ⟨(some 4), 6758, 9, false, 1427⟩, ⟨(some 5), 1175, 0, false, 1175⟩, ⟨(some 9), 7244, 13, false, 932⟩], 0xa00000000000104000000000002000000400020000000000200000⟩,
    0⟩,
  ⟨⟨6101, 0, []⟩,
    ⟨6101, rawLanesWithFallback 6101 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4580)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9644, 10, true, 6301⟩], 0x200000000000000000000⟩,
    0⟩,
  ⟨⟨6113, 0, []⟩,
    ⟨6113, rawLanesWithFallback 6113 0 #v[(decodePositions 5 0x94c10f32e188842fda85537), ((Nat.shiftLeft 1 37776) ||| (Nat.shiftLeft 1 39158)), (decodePositions 10 0x4d7087fcd0f232195842bed8532f0a3f20fbf017b982714), 0, ((Nat.shiftLeft 1 32717)), (decodePositions 9 0x8d5f11998233203ccb865920c44a15f68191e030b7), ((Nat.shiftLeft 1 12151) ||| (Nat.shiftLeft 1 19470) ||| (Nat.shiftLeft 1 39939)), (decodePositions 5 0x94b6115d61a210281205010), (decodePositions 8 0xf3341e4a837c0862be0b35e15f68185e81ea2), ((Nat.shiftLeft 1 24941)), 0, (decodePositions 5 0x9c03135c2268104c7b08ce2), ((Nat.shiftLeft 1 24823)), (decodePositions 6 0x48f9068700a28014090191c00ae7), 0, ((Nat.shiftLeft 1 13507) ||| (Nat.shiftLeft 1 19786) ||| (Nat.shiftLeft 1 20476)), (decodePositions 6 0x462f88aeb0d0d0152e02a5785024), ((Nat.shiftLeft 1 1919) ||| (Nat.shiftLeft 1 37456) ||| (Nat.shiftLeft 1 37776)), ((Nat.shiftLeft 1 17387) ||| (Nat.shiftLeft 1 19470)), 0, ((Nat.shiftLeft 1 24501) ||| (Nat.shiftLeft 1 31018) ||| (Nat.shiftLeft 1 37563)), ((Nat.shiftLeft 1 19470) ||| (Nat.shiftLeft 1 37776) ||| (Nat.shiftLeft 1 39939)), (decodePositions 8 0x123e424224462f884d70f7b014090191c02e51), ((Nat.shiftLeft 1 17387))], [⟨(some 0), 6390, 5, true, 2587⟩, ⟨(some 1), 10430, 11, false, 1978⟩, ⟨(some 2), 8903, 1, true, 3767⟩, ⟨(some 3), 9626, 11, true, 9066⟩, ⟨(some 6), 20992, 4, true, 5821⟩, ⟨(some 7), 26392, 15, false, 6040⟩, ⟨(some 8), 36276, 3, false, 1891⟩, ⟨(some 9), 7301, 13, false, 3094⟩], 0x4a180340200000883406808001030040380000228680c01b0b0040018180a006⟩,
    0⟩,
  ⟨⟨6117, 0, []⟩,
    ⟨6117, rawLanesWithFallback 6117 0 #v[((Nat.shiftLeft 1 26363)), 0, 0, ((Nat.shiftLeft 1 21060) ||| (Nat.shiftLeft 1 21093) ||| (Nat.shiftLeft 1 36674)), 0, 0, 0, ((Nat.shiftLeft 1 26145)), 0, ((Nat.shiftLeft 1 980)), 0, 0, 0, ((Nat.shiftLeft 1 36086)), ((Nat.shiftLeft 1 26145)), 0, ((Nat.shiftLeft 1 13784) ||| (Nat.shiftLeft 1 21233) ||| (Nat.shiftLeft 1 31557)), 0, 0, ((Nat.shiftLeft 1 26142) ||| (Nat.shiftLeft 1 26316)), ((Nat.shiftLeft 1 28171)), 0, 0, 0], [⟨(some 0), 6385, 12, true, 3507⟩, ⟨(some 2), 8884, 15, false, 1820⟩, ⟨(some 3), 9639, 0, false, 9639⟩, ⟨(some 4), 6814, 0, false, 6814⟩, ⟨(some 6), 20996, 10, false, 8929⟩, ⟨(some 8), 36273, 8, false, 6117⟩, ⟨(some 9), 7318, 14, false, 471⟩], 0x1041000000030000080010000000020000004000000000c4000000080⟩,
    0⟩,
  ⟨⟨6147, 0, []⟩,
    ⟨6147, rawLanesWithFallback 6147 0 #v[((Nat.shiftLeft 1 10951)), 0, 0, ((Nat.shiftLeft 1 10951)), 0, 0, ((Nat.shiftLeft 1 31593)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21321)), ((Nat.shiftLeft 1 36167)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6679)), 0, 0, 0], [⟨(some 0), 6355, 3, true, 2025⟩, ⟨(some 1), 10473, 11, false, 1847⟩, ⟨(some 2), 9035, 0, false, 9035⟩, ⟨(some 4), 6882, 5, true, 1109⟩, ⟨(some 7), 26217, 9, true, 6417⟩], 0x80000000000000000000004004000000000000800000001000000100⟩,
    0⟩
]

private theorem apcqiReplayRows9_28_checked : apcqiReplayRows9_28.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_28_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_28 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_28_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
