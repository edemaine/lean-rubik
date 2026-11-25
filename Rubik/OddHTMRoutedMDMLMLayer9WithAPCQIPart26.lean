module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_26 : List RawMixedReplayRow := [
  ⟨⟨5622, 0, []⟩,
    ⟨5622, rawLanesWithFallback 5622 0 #v[0, 0, ((Nat.shiftLeft 1 11568)), ((Nat.shiftLeft 1 33715) ||| (Nat.shiftLeft 1 39504)), 0, (decodePositions 6 0x49c106cfd0d52815c9423d7023dd), 0, 0, (decodePositions 6 0x49c108be90efb81aa5023d701d80), 0, ((Nat.shiftLeft 1 25306)), 0, 0, ((Nat.shiftLeft 1 3945) ||| (Nat.shiftLeft 1 38008)), ((Nat.shiftLeft 1 21416) ||| (Nat.shiftLeft 1 23568)), 0, 0, 0, ((Nat.shiftLeft 1 14496) ||| (Nat.shiftLeft 1 21688)), ((Nat.shiftLeft 1 20855) ||| (Nat.shiftLeft 1 25306)), 0, 0, (decodePositions 5 0x8be20fc101c6541cfc023e0), 0], [⟨(some 0), 5441, 0, false, 5441⟩, ⟨(some 1), 12103, 3, false, 5441⟩, ⟨(some 4), 5118, 9, false, 2281⟩, ⟨(some 8), 40198, 7, false, 5441⟩, ⟨(some 9), 9224, 6, false, 5441⟩], 0x1818000004048000000000101101000000800000060000020300080408000000⟩,
    0⟩,
  ⟨⟨5800, 0, []⟩,
    ⟨5800, rawLanesWithFallback 5800 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35601)), 0, 0], [⟨(some 0), 5863, 3, false, 5254⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5821, 0, []⟩,
    ⟨5821, rawLanesWithFallback 5821 0 #v[0, 0, ((Nat.shiftLeft 1 24668) ||| (Nat.shiftLeft 1 27187) ||| (Nat.shiftLeft 1 32126)), ((Nat.shiftLeft 1 7299) ||| (Nat.shiftLeft 1 25121)), ((Nat.shiftLeft 1 27187) ||| (Nat.shiftLeft 1 36966)), 0, ((Nat.shiftLeft 1 19354) ||| (Nat.shiftLeft 1 21110)), 0, ((Nat.shiftLeft 1 31151)), ((Nat.shiftLeft 1 3881) ||| (Nat.shiftLeft 1 27205)), ((Nat.shiftLeft 1 4483) ||| (Nat.shiftLeft 1 19601)), (decodePositions 9 0x9c4b1260a1f5f83519851f90a3260b998064d803dc), ((Nat.shiftLeft 1 461) ||| (Nat.shiftLeft 1 31343)), (decodePositions 4 0xa3041408c267c82e51), ((Nat.shiftLeft 1 7299) ||| (Nat.shiftLeft 1 22662)), (decodePositions 11 0x24c14355606aa00c43c166442b6c051f90a3261451c26450015a), (decodePositions 7 0x2432446df856d90ada815358293e84d0d), 0, ((Nat.shiftLeft 1 24668)), ((Nat.shiftLeft 1 16465) ||| (Nat.shiftLeft 1 17977)), ((Nat.shiftLeft 1 21493) ||| (Nat.shiftLeft 1 37065)), ((Nat.shiftLeft 1 20883) ||| (Nat.shiftLeft 1 21110)), ((Nat.shiftLeft 1 19140)), ((Nat.shiftLeft 1 16104) ||| (Nat.shiftLeft 1 27187) ||| (Nat.shiftLeft 1 36966))], [⟨(some 0), 5840, 6, true, 1312⟩, ⟨(some 1), 10261, 2, true, 1312⟩, ⟨(some 3), 10017, 14, false, 6945⟩, ⟨(some 4), 6658, 5, false, 999⟩, ⟨(some 5), 999, 0, false, 999⟩, ⟨(some 8), 36613, 1, true, 1138⟩, ⟨(some 9), 7729, 0, false, 7729⟩], 0xc040081120200400800602c6901103006c8d800010020000880040280980800000⟩,
    0⟩,
  ⟨⟨5824, 0, []⟩,
    ⟨5824, rawLanesWithFallback 5824 0 #v[0, ((Nat.shiftLeft 1 2596) ||| (Nat.shiftLeft 1 20668) ||| (Nat.shiftLeft 1 29708)), 0, 0, (decodePositions 5 0x946d0d740199542fd2826b0), ((Nat.shiftLeft 1 4903)), (decodePositions 9 0x81f80e8181bc2036b5862600a6ac143cc285e00a84), ((Nat.shiftLeft 1 32003) ||| (Nat.shiftLeft 1 36292)), 0, (decodePositions 4 0x128da1d0301ff80122d), 0, (decodePositions 9 0x92be1200a207e03998062600a6ac142f0135800a84), (decodePositions 6 0x4aa608bd30e81813400135801858), ((Nat.shiftLeft 1 36292)), 0, (decodePositions 11 0x24af840fc077330e3901bc20285e03acb072f60dac81358018a6), 0, ((Nat.shiftLeft 1 6232) ||| (Nat.shiftLeft 1 19487) ||| (Nat.shiftLeft 1 38695)), ((Nat.shiftLeft 1 16432) ||| (Nat.shiftLeft 1 37997)), 0, 0, ((Nat.shiftLeft 1 21542) ||| (Nat.shiftLeft 1 37997)), 0, ((Nat.shiftLeft 1 14002) ||| (Nat.shiftLeft 1 14938))], [⟨(some 0), 5839, 3, true, 5242⟩, ⟨(some 1), 10264, 2, true, 1288⟩, ⟨(some 2), 9187, 11, true, 6797⟩, ⟨(some 3), 10019, 9, false, 6875⟩, ⟨(some 4), 6656, 9, true, 999⟩, ⟨(some 5), 1001, 10, true, 999⟩, ⟨(some 6), 21281, 10, false, 6875⟩, ⟨(some 7), 25961, 15, true, 6797⟩, ⟨(some 8), 36616, 1, true, 1288⟩, ⟨(some 9), 7732, 7, true, 5242⟩], 0x200002040000000200c00037c0001011213c000c00000802988001200000106000⟩,
    0⟩,
  ⟨⟨5828, 0, []⟩,
    ⟨5828, rawLanesWithFallback 5828 0 #v[0, ((Nat.shiftLeft 1 19211) ||| (Nat.shiftLeft 1 20049)), 0, 0, ((Nat.shiftLeft 1 897) ||| (Nat.shiftLeft 1 957)), 0, ((Nat.shiftLeft 1 19211) ||| (Nat.shiftLeft 1 20049) ||| (Nat.shiftLeft 1 20569)), ((Nat.shiftLeft 1 16115)), 0, 0, 0, ((Nat.shiftLeft 1 19211)), ((Nat.shiftLeft 1 36230)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5287)), 0, 0], [⟨(some 0), 5832, 3, true, 82⟩, ⟨(some 1), 10268, 2, true, 1267⟩, ⟨(some 2), 9178, 14, false, 6944⟩, ⟨(some 8), 36620, 1, true, 1436⟩, ⟨(some 9), 7751, 0, false, 7751⟩], 0x1000000000000000000000000200400000000000108100040200000102000⟩,
    0⟩,
  ⟨⟨5829, 0, []⟩,
    ⟨5829, rawLanesWithFallback 5829 0 #v[0, 0, ((Nat.shiftLeft 1 11721)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11721) ||| (Nat.shiftLeft 1 21063) ||| (Nat.shiftLeft 1 33407)), 0, 0, 0, 0, 0], [⟨(some 0), 5833, 3, true, 202⟩, ⟨(some 8), 36621, 1, true, 1437⟩, ⟨(some 9), 7750, 14, false, 5385⟩], 0x18080000000000000000000000000000000000000000080000000⟩,
    0⟩,
  ⟨⟨5848, 0, []⟩,
    ⟨5848, rawLanesWithFallback 5848 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22281)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32941)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10288, 2, true, 1931⟩, ⟨(some 6), 21329, 10, false, 9035⟩], 0x8000000000000004000000000000000⟩,
    0⟩,
  ⟨⟨5849, 0, []⟩,
    ⟨5849, rawLanesWithFallback 5849 0 #v[0, ((Nat.shiftLeft 1 21217) ||| (Nat.shiftLeft 1 28073)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12275)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38449)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5814, 9, false, 149⟩, ⟨(some 2), 9233, 6, true, 6117⟩, ⟨(some 4), 6620, 0, false, 6620⟩, ⟨(some 7), 26008, 8, true, 12866⟩], 0x400000000000000000000100000000000000090000⟩,
    0⟩,
  ⟨⟨5852, 0, []⟩,
    ⟨5852, rawLanesWithFallback 5852 0 #v[((Nat.shiftLeft 1 35249)), ((Nat.shiftLeft 1 22325)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15692)), 0, 0, ((Nat.shiftLeft 1 251)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22325))], [⟨(some 0), 5808, 5, false, 61⟩, ⟨(some 3), 9980, 15, true, 1267⟩, ⟨(some 6), 21333, 4, true, 6417⟩, ⟨(some 8), 36690, 3, true, 1162⟩], 0x4000000000000010000000020000000000000000000000000000000000001010⟩,
    0⟩,
  ⟨⟨5854, ((Nat.shiftLeft 1 13925)), []⟩,
    ⟨5854, rawLanesWithFallback 5854 ((Nat.shiftLeft 1 13925)) #v[0, (decodePositions 4 0xd0c214e781ace808c0), ((Nat.shiftLeft 1 2240) ||| (Nat.shiftLeft 1 31851)), ((Nat.shiftLeft 1 10400)), ((Nat.shiftLeft 1 2240)), ((Nat.shiftLeft 1 23885)), (decodePositions 5 0x718b0a73c0ddf81ace808c0), 0, ((Nat.shiftLeft 1 18079) ||| (Nat.shiftLeft 1 31993)), ((Nat.shiftLeft 1 17926) ||| (Nat.shiftLeft 1 35433)), ((Nat.shiftLeft 1 8790)), (decodePositions 4 0x90b00fe781b258359d), 0, (decodePositions 4 0xbabc152e024e280a75), ((Nat.shiftLeft 1 2253) ||| (Nat.shiftLeft 1 10400) ||| (Nat.shiftLeft 1 10405)), ((Nat.shiftLeft 1 2240)), (decodePositions 4 0xfab8125201f9503f23), (decodePositions 11 0x229a442a00539e0a57c114e01e070377e06c960d67404600048c), ((Nat.shiftLeft 1 13725) ||| (Nat.shiftLeft 1 13899) ||| (Nat.shiftLeft 1 22498)), ((Nat.shiftLeft 1 18760)), (decodePositions 4 0x11c2c13c44049e805c3), (decodePositions 6 0x229c0364b06b3a0c99412b2008c0), ((Nat.shiftLeft 1 13927) ||| (Nat.shiftLeft 1 22649) ||| (Nat.shiftLeft 1 23885)), (decodePositions 5 0x8a69098560ddf81ace82805)], [⟨none, 5854, 0, false, 5854⟩, ⟨(some 0), 5813, 4, true, 1987⟩, ⟨(some 1), 10294, 2, true, 1987⟩, ⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 3), 9982, 14, true, 1291⟩, ⟨(some 4), 6615, 0, false, 6615⟩, ⟨(some 5), 1050, 0, false, 1050⟩, ⟨(some 6), 21330, 2, true, 9294⟩, ⟨(some 7), 26010, 8, false, 17882⟩, ⟨(some 8), 36695, 8, true, 6401⟩, ⟨(some 9), 7725, 11, true, 6401⟩], 0x658408243221200c06e5200203048180014004480405002170810200902804c001⟩,
    ((Nat.shiftLeft 1 13925))⟩,
  ⟨⟨5867, 0, []⟩,
    ⟨5867, rawLanesWithFallback 5867 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21470)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5799, 0, false, 5799⟩], 0x8000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5872, 0, []⟩,
    ⟨5872, rawLanesWithFallback 5872 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 37030)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33887)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30587)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 10312, 11, false, 2008⟩, ⟨(some 8), 36708, 3, true, 1817⟩, ⟨(some 9), 7780, 7, true, 5254⟩], 0x200000000000000800000000000000000020000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_26_checked : apcqiReplayRows9_26.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_26_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_26 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_26_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
