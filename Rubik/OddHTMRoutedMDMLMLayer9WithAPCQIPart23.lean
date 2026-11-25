module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_23 : List RawMixedReplayRow := [
  ⟨⟨3446, 0, []⟩,
    ⟨3446, rawLanesWithFallback 3446 0 #v[((Nat.shiftLeft 1 3075) ||| (Nat.shiftLeft 1 3523)), 0, 0, ((Nat.shiftLeft 1 4046)), 0, ((Nat.shiftLeft 1 5472)), 0, ((Nat.shiftLeft 1 21935)), (decodePositions 5 0x6d420b7c614fec0c2980afd), 0, ((Nat.shiftLeft 1 4211)), 0, 0, ((Nat.shiftLeft 1 5472)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5472)), 0], [⟨(some 0), 4018, 0, true, 3766⟩, ⟨(some 3), 3110, 10, false, 1951⟩, ⟨(some 4), 2903, 13, true, 33⟩, ⟨(some 5), 20724, 12, true, 33⟩, ⟨(some 6), 28644, 9, false, 1951⟩, ⟨(some 8), 1999, 0, false, 1999⟩, ⟨(some 9), 33626, 6, true, 3766⟩], 0x100000000000000000000000020000000200006400400000800000400000020⟩,
    0⟩,
  ⟨⟨3507, 0, []⟩,
    ⟨3507, rawLanesWithFallback 3507 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3430)), ((Nat.shiftLeft 1 25763)), 0, 0, ((Nat.shiftLeft 1 31736)), ((Nat.shiftLeft 1 18192)), ((Nat.shiftLeft 1 31736)), ((Nat.shiftLeft 1 25647))], [⟨(some 0), 3955, 10, true, 883⟩, ⟨(some 1), 18626, 10, true, 9294⟩, ⟨(some 8), 1592, 9, true, 878⟩, ⟨(some 9), 33837, 12, true, 6401⟩], 0x4801000040000020000200000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3509, 0, []⟩,
    ⟨3509, rawLanesWithFallback 3509 0 #v[0, 0, 0, ((Nat.shiftLeft 1 29028)), 0, ((Nat.shiftLeft 1 28972)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26117)), 0, ((Nat.shiftLeft 1 28972)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28972)), 0], [⟨(some 2), 3026, 10, false, 1230⟩, ⟨(some 3), 2921, 10, false, 1475⟩, ⟨(some 6), 28739, 9, false, 6879⟩, ⟨(some 7), 7829, 9, false, 6163⟩, ⟨(some 8), 1591, 0, true, 1135⟩], 0x200000000000000000000002000100000000000000000000800040000000000⟩,
    0⟩,
  ⟨⟨3624, 0, []⟩,
    ⟨3624, rawLanesWithFallback 3624 0 #v[0, (decodePositions 6 0x3858056e20762003c4805b1805a0), 0, ((Nat.shiftLeft 1 20132) ||| (Nat.shiftLeft 1 28197)), (decodePositions 6 0x3be803b10037e202d8c0351005a0), (decodePositions 8 0xdbf813a90274983864065d80487008d881136), ((Nat.shiftLeft 1 1440) ||| (Nat.shiftLeft 1 30672)), 0, (decodePositions 7 0x1e1ec3767064580bb82167f8275202929), (decodePositions 4 0x139c826ec0462006267), 0, (decodePositions 4 0xadc40295802d000006), (decodePositions 6 0x29f403b10073280384002d000030), 0, (decodePositions 5 0x88020dc0819084318b84ea4), (decodePositions 4 0x12ae615b8802d000006), 0, (decodePositions 5 0x8c080a39c0961c110201f84), (decodePositions 4 0x135781c2c0109200f12), 0, 0, (decodePositions 7 0x1b7fc2b71051ce06e5807e1005b180a56), 0, (decodePositions 4 0x13760236e8462006267)], [⟨(some 0), 2996, 0, false, 2996⟩, ⟨(some 1), 19224, 3, false, 2996⟩, ⟨(some 2), 4837, 10, false, 883⟩, ⟨(some 3), 2076, 0, false, 2076⟩, ⟨(some 4), 883, 0, false, 883⟩, ⟨(some 5), 23816, 6, false, 883⟩, ⟨(some 6), 28884, 6, false, 2076⟩, ⟨(some 7), 8726, 9, false, 883⟩, ⟨(some 8), 3631, 7, false, 2996⟩, ⟨(some 9), 34104, 6, false, 2996⟩], 0x138002940000004a194000240488000188900003204a00008124048c0000090000⟩,
    0⟩,
  ⟨⟨3629, 0, []⟩,
    ⟨3629, rawLanesWithFallback 3629 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32491)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 884, 0, false, 884⟩], 0x4000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3666, 0, []⟩,
    ⟨3666, rawLanesWithFallback 3666 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8917)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4541)), 0, 0, ((Nat.shiftLeft 1 4541) ||| (Nat.shiftLeft 1 6531)), 0, 0, 0, 0], [⟨(some 3), 2108, 10, false, 1358⟩, ⟨(some 4), 905, 0, false, 905⟩], 0x600000002000000000000020000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3767, 0, []⟩,
    ⟨3767, rawLanesWithFallback 3767 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 14153)), 0, 0, 0, ((Nat.shiftLeft 1 9812)), 0, 0, ((Nat.shiftLeft 1 19164) ||| (Nat.shiftLeft 1 19876)), 0, 0, 0, ((Nat.shiftLeft 1 7743) ||| (Nat.shiftLeft 1 32703)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13585) ||| (Nat.shiftLeft 1 14896)), 0, 0], [⟨(some 1), 18884, 12, false, 9286⟩, ⟨(some 2), 4346, 10, false, 3666⟩, ⟨(some 3), 1961, 10, false, 905⟩, ⟨(some 4), 1358, 0, false, 1358⟩, ⟨(some 9), 33983, 1, false, 5217⟩], 0x80000000000000004000000000808000000100000000000800000000000⟩,
    0⟩,
  ⟨⟨3978, 0, []⟩,
    ⟨3978, rawLanesWithFallback 3978 0 #v[0, ((Nat.shiftLeft 1 3770) ||| (Nat.shiftLeft 1 9002) ||| (Nat.shiftLeft 1 32269)), ((Nat.shiftLeft 1 27157)), (decodePositions 8 0x138581cff03806839af06d7203ab4041a806dd), ((Nat.shiftLeft 1 2823) ||| (Nat.shiftLeft 1 16894)), ((Nat.shiftLeft 1 1947) ||| (Nat.shiftLeft 1 13513)), (decodePositions 6 0x450407e4b0be52156e820ff00a6c), 0, ((Nat.shiftLeft 1 3548) ||| (Nat.shiftLeft 1 18976) ||| (Nat.shiftLeft 1 23922)), ((Nat.shiftLeft 1 1945) ||| (Nat.shiftLeft 1 39961)), ((Nat.shiftLeft 1 3548) ||| (Nat.shiftLeft 1 18500) ||| (Nat.shiftLeft 1 27297)), ((Nat.shiftLeft 1 16894) ||| (Nat.shiftLeft 1 19613)), 0, ((Nat.shiftLeft 1 1947) ||| (Nat.shiftLeft 1 4728)), ((Nat.shiftLeft 1 3548) ||| (Nat.shiftLeft 1 18500)), 0, 0, 0, 0, (decodePositions 7 0x270b03806839af0734a03ab4041a80828), 0, ((Nat.shiftLeft 1 1945)), ((Nat.shiftLeft 1 12804)), ((Nat.shiftLeft 1 1945) ||| (Nat.shiftLeft 1 16894) ||| (Nat.shiftLeft 1 39961))], [⟨(some 0), 3362, 10, false, 150⟩, ⟨(some 1), 19100, 12, false, 8929⟩, ⟨(some 3), 1882, 10, false, 1120⟩, ⟨(some 6), 29179, 15, false, 1120⟩, ⟨(some 8), 3781, 0, true, 2587⟩, ⟨(some 9), 34222, 1, true, 2587⟩], 0xc002020000040c0000000000081240000c008130060000180a08400c0500203000⟩,
    0⟩,
  ⟨⟨4224, 0, []⟩,
    ⟨4224, rawLanesWithFallback 4224 0 #v[0, ((Nat.shiftLeft 1 17671)), 0, (decodePositions 5 0x6fdc0c6f618c000e87811aa), ((Nat.shiftLeft 1 12542) ||| (Nat.shiftLeft 1 31659)), (decodePositions 6 0x3b680636409f4a0956408d8011aa), 0, 0, (decodePositions 4 0xeda013e9412ac811aa), 0, ((Nat.shiftLeft 1 18441)), 0, ((Nat.shiftLeft 1 17671) ||| (Nat.shiftLeft 1 28354)), (decodePositions 5 0x7e710dc0a114041d7302588), (decodePositions 8 0x1379e23020455006fdc0c6f618c000e87811aa), ((Nat.shiftLeft 1 26903)), 0, ((Nat.shiftLeft 1 31659)), 0, ((Nat.shiftLeft 1 18441) ||| (Nat.shiftLeft 1 32048) ||| (Nat.shiftLeft 1 36636)), 0, ((Nat.shiftLeft 1 31659)), ((Nat.shiftLeft 1 15078) ||| (Nat.shiftLeft 1 32369)), 0], [⟨(some 0), 3236, 10, true, 1375⟩, ⟨(some 1), 19345, 12, true, 1375⟩, ⟨(some 8), 4111, 0, true, 1375⟩, ⟨(some 9), 34554, 3, true, 1375⟩], 0x8010000000c0010000000981b034020000100020400000102600c0c00200000⟩,
    0⟩,
  ⟨⟨5167, 0, []⟩,
    ⟨5167, rawLanesWithFallback 5167 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 37890)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37890)), 0, 0, ((Nat.shiftLeft 1 5771) ||| (Nat.shiftLeft 1 10815) ||| (Nat.shiftLeft 1 37890)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15130) ||| (Nat.shiftLeft 1 36004)), ((Nat.shiftLeft 1 37050)), 0, 0, ((Nat.shiftLeft 1 32214)), 0, ((Nat.shiftLeft 1 37890))], [⟨(some 0), 5176, 0, false, 5176⟩, ⟨(some 1), 11527, 3, false, 5176⟩, ⟨(some 8), 40015, 1, false, 8791⟩], 0x400000010000008010100000000000204000001000000000000020000000000000⟩,
    0⟩,
  ⟨⟨5176, 0, []⟩,
    ⟨5176, rawLanesWithFallback 5176 0 #v[0, 0, ((Nat.shiftLeft 1 17668) ||| (Nat.shiftLeft 1 19043) ||| (Nat.shiftLeft 1 19403)), (decodePositions 4 0xa5400bf381757015bf), (decodePositions 4 0x117dc19310280704bcb), (decodePositions 10 0x49f5889a510b0618054287084c0e07f040e378187301569), 0, 0, 0, (decodePositions 5 0x8b8e0d70a1403825e580a5c), 0, (decodePositions 4 0x135e612f2c22820260b), (decodePositions 4 0xc98818524280704bcb), (decodePositions 11 0x24fac48c0089a510b06180542607047b007f040c2d80ab480128), 0, (decodePositions 5 0x937211d7e12f2c253184504), ((Nat.shiftLeft 1 17895) ||| (Nat.shiftLeft 1 19091) ||| (Nat.shiftLeft 1 27691)), 0, (decodePositions 7 0x26bcc49b908ebf1171c12f2c22820260b), (decodePositions 5 0x80a00a5400bf381757015bf), (decodePositions 6 0x441d880600a3e41179c22eb01e4f), 0, 0, (decodePositions 5 0x96160d70a1403825e580a5c)], [⟨(some 0), 5167, 0, false, 5167⟩, ⟨(some 1), 11536, 0, false, 11536⟩, ⟨(some 2), 5133, 7, false, 1978⟩, ⟨(some 3), 5637, 0, true, 5441⟩, ⟨(some 4), 5661, 15, false, 1978⟩, ⟨(some 5), 2297, 10, false, 1978⟩, ⟨(some 6), 23177, 1, true, 5441⟩, ⟨(some 7), 25337, 2, false, 1978⟩, ⟨(some 8), 40024, 6, false, 8152⟩, ⟨(some 9), 8800, 4, false, 8152⟩], 0x470000002060b0278000040a4002030ac134001c20000000020311409014800000⟩,
    0⟩,
  ⟨⟨5180, 0, []⟩,
    ⟨5180, rawLanesWithFallback 5180 0 #v[0, 0, ((Nat.shiftLeft 1 20551)), ((Nat.shiftLeft 1 27409)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23427)), 0, 0, 0, 0], [⟨(some 0), 5160, 3, false, 7⟩, ⟨(some 1), 11540, 0, false, 11540⟩, ⟨(some 9), 8804, 1, true, 7412⟩], 0x80000000000000000000000000000000000000000000500000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_23_checked : apcqiReplayRows9_23.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_23_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_23 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_23_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
