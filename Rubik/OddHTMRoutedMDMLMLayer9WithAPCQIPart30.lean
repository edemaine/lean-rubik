module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_30 : List RawMixedReplayRow := [
  ⟨⟨6239, 0, []⟩,
    ⟨6239, rawLanesWithFallback 6239 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35425)), 0, ((Nat.shiftLeft 1 21456)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21315)), 0, 0], [⟨(some 0), 6268, 0, false, 6268⟩, ⟨(some 5), 835, 0, true, 757⟩, ⟨(some 8), 36127, 8, true, 5189⟩], 0x200000000000000000000000000004001000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6268, 0, []⟩,
    ⟨6268, rawLanesWithFallback 6268 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20843)), ((Nat.shiftLeft 1 31650)), 0, ((Nat.shiftLeft 1 20146) ||| (Nat.shiftLeft 1 21061) ||| (Nat.shiftLeft 1 30151)), 0, 0, ((Nat.shiftLeft 1 1158)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29732)), ((Nat.shiftLeft 1 29719)), ((Nat.shiftLeft 1 27327)), 0, 0, 0, 0], [⟨(some 0), 6239, 0, false, 6239⟩, ⟨(some 1), 10600, 2, false, 1815⟩, ⟨(some 4), 6525, 7, false, 1259⟩, ⟨(some 5), 1259, 0, false, 1259⟩, ⟨(some 7), 26458, 7, false, 9286⟩, ⟨(some 8), 36513, 7, false, 6239⟩], 0x4000100200000000000020000000a00002000080000000000000000⟩,
    0⟩,
  ⟨⟨6273, 0, []⟩,
    ⟨6273, rawLanesWithFallback 6273 0 #v[0, 0, 0, ((Nat.shiftLeft 1 683)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16291)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 683)), 0, 0, 0], [⟨(some 2), 9272, 8, false, 7882⟩, ⟨(some 3), 9515, 11, true, 7427⟩, ⟨(some 7), 26451, 4, false, 2721⟩], 0x100000000000000000000100000000000000000000000001000000000⟩,
    0⟩,
  ⟨⟨6281, 0, []⟩,
    ⟨6281, rawLanesWithFallback 6281 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21553)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20952)), 0, 0, 0, 0], [⟨(some 2), 9278, 4, false, 8254⟩], 0x100000000000000000000000020000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6286, 0, []⟩,
    ⟨6286, rawLanesWithFallback 6286 0 #v[0, ((Nat.shiftLeft 1 1521) ||| (Nat.shiftLeft 1 22994)), 0, 0, ((Nat.shiftLeft 1 22994) ||| (Nat.shiftLeft 1 32073)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22994)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6221, 4, true, 1257⟩, ⟨(some 1), 10605, 11, false, 1917⟩], 0x4000000000000000000600000001000⟩,
    0⟩,
  ⟨⟨6301, 0, []⟩,
    ⟨6301, rawLanesWithFallback 6301 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21588) ||| (Nat.shiftLeft 1 22228) ||| (Nat.shiftLeft 1 27174)), ((Nat.shiftLeft 1 9317)), ((Nat.shiftLeft 1 4472) ||| (Nat.shiftLeft 1 4478) ||| (Nat.shiftLeft 1 30917)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 5 0x7bfa0d44819dd02b6a05454), 0, 0, 0, (decodePositions 4 0xf7f41a8902b6a05454), ((Nat.shiftLeft 1 9317)), ((Nat.shiftLeft 1 21715) ||| (Nat.shiftLeft 1 22925))], [⟨(some 2), 9305, 11, true, 8565⟩, ⟨(some 3), 9548, 4, false, 8156⟩, ⟨(some 6), 21391, 7, false, 8156⟩, ⟨(some 8), 36498, 1, true, 1194⟩], 0x420020400000000000800000000000000000000000000002000401000000000000⟩,
    0⟩,
  ⟨⟨6305, 0, []⟩,
    ⟨6305, rawLanesWithFallback 6305 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24859)), 0, ((Nat.shiftLeft 1 24859)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18967)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9301, 14, false, 7436⟩, ⟨(some 4), 6537, 13, true, 2015⟩, ⟨(some 5), 1276, 4, true, 184⟩], 0x800000000000000000000000800001000000000000000⟩,
    0⟩,
  ⟨⟨6307, 0, []⟩,
    ⟨6307, rawLanesWithFallback 6307 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22074)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12222)), 0, ((Nat.shiftLeft 1 19504) ||| (Nat.shiftLeft 1 21458)), 0, 0, 0, ((Nat.shiftLeft 1 753) ||| (Nat.shiftLeft 1 11793) ||| (Nat.shiftLeft 1 27268)), 0, 0, ((Nat.shiftLeft 1 27268)), 0, 0, ((Nat.shiftLeft 1 2072) ||| (Nat.shiftLeft 1 22873)), 0, 0], [⟨(some 0), 6195, 4, false, 3407⟩, ⟨(some 1), 10629, 2, true, 899⟩, ⟨(some 3), 9536, 11, true, 8818⟩, ⟨(some 6), 21406, 7, false, 8818⟩, ⟨(some 8), 36492, 1, true, 1348⟩, ⟨(some 9), 7507, 5, true, 6427⟩], 0x10000002000000082800000000004001000000000000040000000000000⟩,
    0⟩,
  ⟨⟨6310, 0, []⟩,
    ⟨6310, rawLanesWithFallback 6310 0 #v[0, 0, ((Nat.shiftLeft 1 3969) ||| (Nat.shiftLeft 1 18194)), ((Nat.shiftLeft 1 16076) ||| (Nat.shiftLeft 1 24291) ||| (Nat.shiftLeft 1 33495)), 0, (decodePositions 5 0x8cca10baa1f1f02a0b03ae7), 0, 0, ((Nat.shiftLeft 1 13364) ||| (Nat.shiftLeft 1 21223)), 0, (decodePositions 5 0x84df0beea154a025b183ad5), 0, 0, (decodePositions 4 0x119941ead02c4c8227c), (decodePositions 4 0x1204a140f0256d0329b), 0, 0, 0, 0, (decodePositions 6 0x48e2055460a078088980f6f8092d), 0, 0, ((Nat.shiftLeft 1 13520)), 0], [⟨(some 0), 6197, 4, true, 1379⟩, ⟨(some 1), 10631, 2, true, 1379⟩, ⟨(some 2), 9294, 0, false, 9294⟩, ⟨(some 4), 6542, 6, false, 1291⟩, ⟨(some 5), 1291, 0, false, 1291⟩, ⟨(some 7), 26442, 6, false, 9294⟩, ⟨(some 8), 36495, 1, true, 1379⟩, ⟨(some 9), 7510, 5, true, 1379⟩], 0x800000008140000000000090981000001828000220000031300008080800000⟩,
    0⟩,
  ⟨⟨6323, 0, []⟩,
    ⟨6323, rawLanesWithFallback 6323 0 #v[0, 0, ((Nat.shiftLeft 1 1020) ||| (Nat.shiftLeft 1 29464) ||| (Nat.shiftLeft 1 36685)), 0, 0, ((Nat.shiftLeft 1 4385) ||| (Nat.shiftLeft 1 23666) ||| (Nat.shiftLeft 1 36471)), (decodePositions 6 0x366105bd209b6613618232002c7e), ((Nat.shiftLeft 1 35033)), 0, 0, 0, ((Nat.shiftLeft 1 22952) ||| (Nat.shiftLeft 1 27842)), 0, 0, ((Nat.shiftLeft 1 4410) ||| (Nat.shiftLeft 1 17723) ||| (Nat.shiftLeft 1 24465)), ((Nat.shiftLeft 1 23506) ||| (Nat.shiftLeft 1 33590) ||| (Nat.shiftLeft 1 36214)), 0, ((Nat.shiftLeft 1 27842) ||| (Nat.shiftLeft 1 36685)), ((Nat.shiftLeft 1 4617) ||| (Nat.shiftLeft 1 22952)), ((Nat.shiftLeft 1 23300) ||| (Nat.shiftLeft 1 23548) ||| (Nat.shiftLeft 1 31281)), ((Nat.shiftLeft 1 13750) ||| (Nat.shiftLeft 1 24652)), (decodePositions 4 0x113602245c0904803fc), ((Nat.shiftLeft 1 23553) ||| (Nat.shiftLeft 1 30069) ||| (Nat.shiftLeft 1 35839)), 0], [⟨(some 0), 6183, 0, false, 6183⟩, ⟨(some 1), 10571, 2, false, 1479⟩, ⟨(some 2), 9320, 11, true, 6082⟩, ⟨(some 4), 6488, 13, false, 853⟩, ⟨(some 5), 1241, 0, false, 1241⟩, ⟨(some 7), 26477, 4, true, 899⟩, ⟨(some 8), 36597, 7, false, 6875⟩, ⟨(some 9), 7523, 8, false, 7067⟩], 0x80a14006804421000004108900000060000000000801c012100000180000000⟩,
    0⟩,
  ⟨⟨6335, 0, []⟩,
    ⟨6335, rawLanesWithFallback 6335 0 #v[((Nat.shiftLeft 1 21506) ||| (Nat.shiftLeft 1 32277)), ((Nat.shiftLeft 1 3145) ||| (Nat.shiftLeft 1 4023) ||| (Nat.shiftLeft 1 21184)), ((Nat.shiftLeft 1 31651)), 0, 0, 0, ((Nat.shiftLeft 1 3145)), ((Nat.shiftLeft 1 13249)), 0, ((Nat.shiftLeft 1 2959) ||| (Nat.shiftLeft 1 17582)), 0, ((Nat.shiftLeft 1 30607)), ((Nat.shiftLeft 1 17582) ||| (Nat.shiftLeft 1 31651)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21184) ||| (Nat.shiftLeft 1 35478)), 0, ((Nat.shiftLeft 1 21184))], [⟨(some 0), 6172, 5, true, 1487⟩, ⟨(some 1), 10583, 1, true, 1487⟩, ⟨(some 8), 36591, 8, true, 7007⟩, ⟨(some 9), 7535, 11, true, 7007⟩], 0x4000030000000000000000000000600008002010008000080000000080001202⟩,
    0⟩,
  ⟨⟨6346, 0, []⟩,
    ⟨6346, rawLanesWithFallback 6346 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21511)), ((Nat.shiftLeft 1 18937)), ((Nat.shiftLeft 1 34232)), 0, 0, ((Nat.shiftLeft 1 11637) ||| (Nat.shiftLeft 1 17870) ||| (Nat.shiftLeft 1 36555)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21511) ||| (Nat.shiftLeft 1 38512)), 0, 0, ((Nat.shiftLeft 1 24395)), ((Nat.shiftLeft 1 22197)), ((Nat.shiftLeft 1 20169) ||| (Nat.shiftLeft 1 21511)), 0, ((Nat.shiftLeft 1 18937)), (decodePositions 4 0xaf380b55003e88010f), ((Nat.shiftLeft 1 18937))], [⟨(some 0), 6158, 6, true, 1193⟩, ⟨(some 2), 9250, 1, false, 2587⟩, ⟨(some 3), 9489, 13, false, 5217⟩, ⟨(some 4), 6562, 7, false, 1312⟩, ⟨(some 5), 1312, 0, false, 1312⟩, ⟨(some 6), 21461, 10, false, 5217⟩, ⟨(some 7), 26500, 4, false, 2587⟩, ⟨(some 8), 36565, 3, true, 1193⟩], 0x80b08040000140400400000082000000000000003020000000110004000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_30_checked : apcqiReplayRows9_30.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_30_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_30 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_30_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
