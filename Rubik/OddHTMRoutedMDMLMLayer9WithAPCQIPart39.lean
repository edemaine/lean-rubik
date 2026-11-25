module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_39 : List RawMixedReplayRow := [
  ⟨⟨9294, 0, []⟩,
    ⟨9294, rawLanesWithFallback 9294 0 #v[((Nat.shiftLeft 1 23405)), ((Nat.shiftLeft 1 11389) ||| (Nat.shiftLeft 1 23904)), 0, ((Nat.shiftLeft 1 20624)), 0, ((Nat.shiftLeft 1 20624) ||| (Nat.shiftLeft 1 25090) ||| (Nat.shiftLeft 1 33665)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36865)), ((Nat.shiftLeft 1 11389) ||| (Nat.shiftLeft 1 21015) ||| (Nat.shiftLeft 1 31512)), ((Nat.shiftLeft 1 24824)), ((Nat.shiftLeft 1 25090) ||| (Nat.shiftLeft 1 33250)), ((Nat.shiftLeft 1 20624) ||| (Nat.shiftLeft 1 35265)), ((Nat.shiftLeft 1 21015)), ((Nat.shiftLeft 1 24827) ||| (Nat.shiftLeft 1 27783)), ((Nat.shiftLeft 1 14976) ||| (Nat.shiftLeft 1 18302)), ((Nat.shiftLeft 1 23904)), ((Nat.shiftLeft 1 12992)), 0, ((Nat.shiftLeft 1 9341) ||| (Nat.shiftLeft 1 23323)), ((Nat.shiftLeft 1 29900) ||| (Nat.shiftLeft 1 32956)), ((Nat.shiftLeft 1 14992) ||| (Nat.shiftLeft 1 36555))], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩, ⟨(some 2), 9535, 0, false, 9535⟩, ⟨(some 3), 6542, 6, false, 1291⟩, ⟨(some 4), 6310, 0, false, 6310⟩, ⟨(some 6), 24386, 10, false, 9294⟩, ⟨(some 7), 29424, 0, false, 29424⟩, ⟨(some 8), 39367, 1, false, 1111⟩, ⟨(some 9), 5698, 5, false, 1111⟩], 0x200a01010000048001460002088042010500800000000000000a00004000008002⟩,
    0⟩,
  ⟨⟨9535, 0, []⟩,
    ⟨9535, rawLanesWithFallback 9535 0 #v[((Nat.shiftLeft 1 25460)), ((Nat.shiftLeft 1 13779) ||| (Nat.shiftLeft 1 21974) ||| (Nat.shiftLeft 1 31006)), ((Nat.shiftLeft 1 21703) ||| (Nat.shiftLeft 1 32214)), 0, 0, ((Nat.shiftLeft 1 21168) ||| (Nat.shiftLeft 1 25460) ||| (Nat.shiftLeft 1 36661)), (decodePositions 5 0x791e0f11215758281f83a7d), 0, ((Nat.shiftLeft 1 21977) ||| (Nat.shiftLeft 1 22015)), ((Nat.shiftLeft 1 20503) ||| (Nat.shiftLeft 1 32209) ||| (Nat.shiftLeft 1 33607)), ((Nat.shiftLeft 1 13797) ||| (Nat.shiftLeft 1 20765) ||| (Nat.shiftLeft 1 21168)), 0, ((Nat.shiftLeft 1 20543) ||| (Nat.shiftLeft 1 22780)), ((Nat.shiftLeft 1 21977)), ((Nat.shiftLeft 1 25460)), ((Nat.shiftLeft 1 4892) ||| (Nat.shiftLeft 1 13779) ||| (Nat.shiftLeft 1 19194)), 0, ((Nat.shiftLeft 1 26894)), 0, (decodePositions 4 0xabb2132dc1b8a8113c), ((Nat.shiftLeft 1 21977)), ((Nat.shiftLeft 1 20543)), ((Nat.shiftLeft 1 25460)), (decodePositions 5 0x791e0a07e0dcf805f2008b5)], [⟨(some 0), 7408, 0, false, 7408⟩, ⟨(some 1), 14471, 3, false, 7408⟩, ⟨(some 2), 6542, 6, false, 1291⟩, ⟨(some 3), 6310, 0, false, 6310⟩, ⟨(some 4), 9294, 0, false, 9294⟩, ⟨(some 5), 4555, 10, false, 1291⟩, ⟨(some 6), 24629, 9, false, 6310⟩, ⟨(some 7), 29665, 9, false, 9294⟩, ⟨(some 8), 35647, 2, false, 2996⟩, ⟨(some 9), 9528, 4, false, 2996⟩], 0x8780200802025000008000210020040880000a80500a0012c92400000003214020⟩,
    0⟩,
  ⟨⟨9631, 0, []⟩,
    ⟨9631, rawLanesWithFallback 9631 0 #v[0, 0, 0, ((Nat.shiftLeft 1 32228)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32228)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32228)), 0], [⟨(some 3), 6104, 6, false, 5349⟩, ⟨(some 6), 25181, 4, false, 5349⟩], 0x40000000000000000000004000000000000000000000000000010000000000⟩,
    0⟩,
  ⟨⟨9639, 0, []⟩,
    ⟨9639, rawLanesWithFallback 9639 0 #v[(decodePositions 6 0x37c684d6809abe133d02398842bd), 0, ((Nat.shiftLeft 1 22922) ||| (Nat.shiftLeft 1 23398) ||| (Nat.shiftLeft 1 39842)), ((Nat.shiftLeft 1 1765) ||| (Nat.shiftLeft 1 31145) ||| (Nat.shiftLeft 1 37677)), ((Nat.shiftLeft 1 39842)), (decodePositions 6 0x4966091410f3521aeb007c380a83), 0, ((Nat.shiftLeft 1 2396) ||| (Nat.shiftLeft 1 16898) ||| (Nat.shiftLeft 1 17106)), 0, 0, 0, ((Nat.shiftLeft 1 19663) ||| (Nat.shiftLeft 1 22922)), ((Nat.shiftLeft 1 2378) ||| (Nat.shiftLeft 1 19663) ||| (Nat.shiftLeft 1 22922)), (decodePositions 7 0x245043cd4842bd083b2105840c1200a83), 0, 0, (decodePositions 12 0x136bc251502b7c8516509c0c131d82228843d606a5805b7808bf01087), 0, 0, ((Nat.shiftLeft 1 3975) ||| (Nat.shiftLeft 1 37167)), (decodePositions 7 0x244f8480307e090ab7215668267380f87), 0, 0, ((Nat.shiftLeft 1 19663) ||| (Nat.shiftLeft 1 37155))], [⟨(some 0), 7907, 0, false, 7907⟩, ⟨(some 1), 14751, 10, false, 11733⟩, ⟨(some 2), 6814, 0, false, 6814⟩, ⟨(some 3), 6117, 0, false, 6117⟩, ⟨(some 6), 25193, 1, false, 6117⟩, ⟨(some 7), 29941, 1, false, 6814⟩, ⟨(some 8), 35557, 2, true, 165⟩, ⟨(some 9), 9406, 7, true, 165⟩], 0x820000006060040000070e000003010121040000000000c0010300401d01800602⟩,
    0⟩,
  ⟨⟨9655, 0, []⟩,
    ⟨9655, rawLanesWithFallback 9655 0 #v[((Nat.shiftLeft 1 23386)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23386)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23386)), 0, ((Nat.shiftLeft 1 25988)), 0, 0, 0, ((Nat.shiftLeft 1 27006)), 0, 0, 0, 0], [⟨(some 2), 6770, 6, false, 1004⟩, ⟨(some 3), 6064, 6, false, 5829⟩, ⟨(some 7), 29905, 9, false, 9028⟩], 0x100000000002000004000000000000080000000000000000000100⟩,
    0⟩,
  ⟨⟨9747, 0, []⟩,
    ⟨9747, rawLanesWithFallback 9747 0 #v[((Nat.shiftLeft 1 20730)), ((Nat.shiftLeft 1 21359) ||| (Nat.shiftLeft 1 21615)), ((Nat.shiftLeft 1 37127)), 0, 0, ((Nat.shiftLeft 1 27158)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32247)), ((Nat.shiftLeft 1 31256)), 0, ((Nat.shiftLeft 1 30978)), ((Nat.shiftLeft 1 20730)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21870) ||| (Nat.shiftLeft 1 26987))], [⟨(some 1), 14792, 4, false, 7124⟩, ⟨(some 2), 6875, 0, false, 6875⟩, ⟨(some 3), 6158, 6, true, 1193⟩, ⟨(some 7), 29817, 3, false, 19367⟩, ⟨(some 9), 9778, 5, false, 1167⟩], 0x800000000000000000001001000002010000000000000000000200000004082010⟩,
    0⟩,
  ⟨⟨11536, 0, []⟩,
    ⟨11536, rawLanesWithFallback 11536 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24568)), 0, 0, ((Nat.shiftLeft 1 33268)), 0, ((Nat.shiftLeft 1 33268)), 0, 0, 0, ((Nat.shiftLeft 1 8188) ||| (Nat.shiftLeft 1 24568) ||| (Nat.shiftLeft 1 25720)), 0, ((Nat.shiftLeft 1 33268)), ((Nat.shiftLeft 1 25720)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24568))], [⟨(some 2), 31533, 1, false, 11705⟩, ⟨(some 3), 39568, 1, false, 11920⟩, ⟨(some 4), 19677, 9, false, 11705⟩, ⟨(some 5), 11801, 8, false, 11705⟩, ⟨(some 9), 22084, 4, false, 5176⟩], 0x800000000000000201000001000000000040000200000000400000000000000000⟩,
    0⟩,
  ⟨⟨11540, 0, []⟩,
    ⟨11540, rawLanesWithFallback 11540 0 #v[0, 0, ((Nat.shiftLeft 1 1024) ||| (Nat.shiftLeft 1 1351)), (decodePositions 6 0x46fe881650ef1e1ac502dca0511f), ((Nat.shiftLeft 1 33121)), ((Nat.shiftLeft 1 15457) ||| (Nat.shiftLeft 1 20077) ||| (Nat.shiftLeft 1 23409)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x106322058402a380400), (decodePositions 4 0xd6321ac50324203f98), 0, 0, 0, 0, 0, (decodePositions 8 0x102da1b0502db604e6d09cc00fe60074300e78), 0, ((Nat.shiftLeft 1 1024) ||| (Nat.shiftLeft 1 1063)), 0, 0], [⟨(some 8), 13065, 6, true, 7408⟩, ⟨(some 9), 22103, 4, true, 7408⟩], 0x100000c0000000000000003006000000000000000000300400c0180000000⟩,
    0⟩,
  ⟨⟨11589, 0, []⟩,
    ⟨11589, rawLanesWithFallback 11589 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 29127)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29079)), 0, ((Nat.shiftLeft 1 265)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29121)), 0, ((Nat.shiftLeft 1 29127))], [⟨(some 0), 11593, 8, false, 184⟩, ⟨(some 1), 5229, 0, false, 5229⟩, ⟨(some 8), 12968, 15, false, 184⟩], 0x400000020000000000000000000000000004000020000000000020000000000000⟩,
    0⟩,
  ⟨⟨11609, 0, []⟩,
    ⟨11609, rawLanesWithFallback 11609 0 #v[0, 0, ((Nat.shiftLeft 1 9894)), 0, 0, ((Nat.shiftLeft 1 9491)), ((Nat.shiftLeft 1 27671) ||| (Nat.shiftLeft 1 39465)), (decodePositions 4 0xe8c41b0a035f906224), ((Nat.shiftLeft 1 9491)), 0, 0, ((Nat.shiftLeft 1 8768) ||| (Nat.shiftLeft 1 29521) ||| (Nat.shiftLeft 1 37722)), 0, ((Nat.shiftLeft 1 27688)), ((Nat.shiftLeft 1 27634) ||| (Nat.shiftLeft 1 29794)), ((Nat.shiftLeft 1 35022)), 0, ((Nat.shiftLeft 1 27671)), 0, ((Nat.shiftLeft 1 9080)), 0, ((Nat.shiftLeft 1 5602)), ((Nat.shiftLeft 1 27688)), ((Nat.shiftLeft 1 8997))], [⟨(some 0), 11574, 5, true, 184⟩, ⟨(some 2), 31553, 6, true, 6093⟩, ⟨(some 3), 39497, 1, false, 1845⟩, ⟨(some 4), 19580, 13, true, 5852⟩, ⟨(some 6), 11957, 4, true, 1437⟩, ⟨(some 8), 13050, 12, false, 5356⟩, ⟨(some 9), 22109, 10, false, 7384⟩], 0x400022000000200010000080004010000c04000000100318004000000100000000⟩,
    0⟩,
  ⟨⟨11705, 0, []⟩,
    ⟨11705, rawLanesWithFallback 11705 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23848) ||| (Nat.shiftLeft 1 32604) ||| (Nat.shiftLeft 1 37563)), 0, ((Nat.shiftLeft 1 9150) ||| (Nat.shiftLeft 1 19493)), 0, 0, ((Nat.shiftLeft 1 28806)), ((Nat.shiftLeft 1 3059)), ((Nat.shiftLeft 1 23848) ||| (Nat.shiftLeft 1 32604) ||| (Nat.shiftLeft 1 37563)), 0, ((Nat.shiftLeft 1 9579)), ((Nat.shiftLeft 1 28806)), ((Nat.shiftLeft 1 23848) ||| (Nat.shiftLeft 1 32604) ||| (Nat.shiftLeft 1 37563)), 0, 0, 0, 0, (decodePositions 4 0x125761fd70384305d28), 0, 0, ((Nat.shiftLeft 1 28806)), 0], [⟨(some 0), 11718, 6, true, 1978⟩, ⟨(some 1), 5105, 7, true, 1978⟩, ⟨(some 6), 11801, 8, false, 11705⟩, ⟨(some 8), 13573, 1, true, 1978⟩], 0x8000000040c0000000000001900004000818400020000010100000c00000000⟩,
    0⟩,
  ⟨⟨11733, 0, []⟩,
    ⟨11733, rawLanesWithFallback 11733 0 #v[0, ((Nat.shiftLeft 1 24151)), ((Nat.shiftLeft 1 3438)), (decodePositions 7 0x257f4418b060a40a4d40c90807e000d2f), (decodePositions 4 0x1070c1d7f437de02ebd), (decodePositions 6 0x3f86871000dce41982c1a45004cd), ((Nat.shiftLeft 1 11965) ||| (Nat.shiftLeft 1 13461) ||| (Nat.shiftLeft 1 24151)), 0, (decodePositions 5 0x7ddf01f8002b800110801f9), (decodePositions 4 0x1352622898346b8628b), (decodePositions 7 0x257f4418b07bf00c148149a812f900ae0), ((Nat.shiftLeft 1 17417) ||| (Nat.shiftLeft 1 26735)), ((Nat.shiftLeft 1 17417) ||| (Nat.shiftLeft 1 26735) ||| (Nat.shiftLeft 1 30208)), (decodePositions 8 0x12930202643eef87c0306e5e0db94178c80fc0), (decodePositions 8 0x130761982c2c410428d07fb20d2500b27014ed), ((Nat.shiftLeft 1 3412) ||| (Nat.shiftLeft 1 28525)), 0, ((Nat.shiftLeft 1 24151) ||| (Nat.shiftLeft 1 31615) ||| (Nat.shiftLeft 1 33670)), ((Nat.shiftLeft 1 28153)), ((Nat.shiftLeft 1 13460) ||| (Nat.shiftLeft 1 17037) ||| (Nat.shiftLeft 1 38971)), 0, ((Nat.shiftLeft 1 13461) ||| (Nat.shiftLeft 1 24151)), (decodePositions 10 0x40f5881db0e87a1c42037390660b07f380bc700b27014ed), (decodePositions 9 0x9b600ec001bdb4248c0432007e4a077080ab300a99)], [⟨(some 0), 11689, 4, false, 1978⟩, ⟨(some 1), 5133, 7, false, 1978⟩, ⟨(some 2), 31077, 15, false, 6797⟩, ⟨(some 3), 39376, 1, false, 1120⟩, ⟨(some 6), 11850, 3, false, 1120⟩, ⟨(some 8), 13643, 2, false, 7911⟩, ⟨(some 9), 21765, 10, false, 9639⟩], 0x41d81a020000280120100000421b0301c028059014020010120200610400a00000⟩,
    0⟩
]

private theorem apcqiReplayRows9_39_checked : apcqiReplayRows9_39.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_39_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_39 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
