module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_38 : List RawMixedReplayRow := [
  ⟨⟨8598, 0, []⟩,
    ⟨8598, rawLanesWithFallback 8598 0 #v[0, ((Nat.shiftLeft 1 20919) ||| (Nat.shiftLeft 1 21154)), 0, ((Nat.shiftLeft 1 3726)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x120c618cf82dac8389e), ((Nat.shiftLeft 1 23507)), 0, 0, 0, 0, 0, (decodePositions 6 0x4d8b898a6120c6190342cf482093), 0, ((Nat.shiftLeft 1 25613) ||| (Nat.shiftLeft 1 36963)), 0], [⟨(some 0), 8945, 10, true, 6405⟩, ⟨(some 1), 13647, 12, true, 6405⟩, ⟨(some 8), 36935, 8, true, 6405⟩, ⟨(some 9), 8585, 11, true, 6405⟩], 0x808002060000000000000000b03000000000000000000000000000800002000⟩,
    0⟩,
  ⟨⟨8791, 0, []⟩,
    ⟨8791, rawLanesWithFallback 8791 0 #v[0, ((Nat.shiftLeft 1 24815)), (decodePositions 4 0xeb38183bc199a00c7d), 0, 0, ((Nat.shiftLeft 1 34343) ||| (Nat.shiftLeft 1 40270)), ((Nat.shiftLeft 1 24815)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13108) ||| (Nat.shiftLeft 1 14569) ||| (Nat.shiftLeft 1 24815)), 0, 0, ((Nat.shiftLeft 1 28603)), ((Nat.shiftLeft 1 3197) ||| (Nat.shiftLeft 1 24815) ||| (Nat.shiftLeft 1 30108)), 0, ((Nat.shiftLeft 1 24815)), ((Nat.shiftLeft 1 24815)), ((Nat.shiftLeft 1 21550)), 0, ((Nat.shiftLeft 1 24815)), ((Nat.shiftLeft 1 9144) ||| (Nat.shiftLeft 1 34343) ||| (Nat.shiftLeft 1 40270)), 0], [⟨(some 2), 9392, 13, true, 2587⟩, ⟨(some 3), 6994, 7, true, 5441⟩, ⟨(some 5), 3781, 0, true, 2587⟩, ⟨(some 6), 23955, 4, true, 5441⟩, ⟨(some 7), 28969, 8, true, 2587⟩, ⟨(some 8), 39264, 0, false, 39264⟩], 0x540040004000208000013080000000310000000000000204400000064080000⟩,
    0⟩,
  ⟨⟨8818, 0, []⟩,
    ⟨8818, rawLanesWithFallback 8818 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2566) ||| (Nat.shiftLeft 1 35393)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38090))], [⟨(some 8), 39249, 15, true, 3767⟩, ⟨(some 9), 5212, 5, true, 1495⟩], 0x800000000000000030000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨8819, 0, []⟩,
    ⟨8819, rawLanesWithFallback 8819 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14913)), 0, 0, ((Nat.shiftLeft 1 12756) ||| (Nat.shiftLeft 1 24586)), 0, 0, 0, 0], [⟨(some 2), 9420, 7, true, 1820⟩, ⟨(some 7), 28949, 13, false, 9286⟩], 0x2000000000800000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨8929, 0, []⟩,
    ⟨8929, rawLanesWithFallback 8929 0 #v[((Nat.shiftLeft 1 25023) ||| (Nat.shiftLeft 1 29439)), (decodePositions 4 0x1301e0b4e40b3381637), ((Nat.shiftLeft 1 25037)), 0, 0, (decodePositions 4 0x13a9a149e41c3300a23), ((Nat.shiftLeft 1 5735) ||| (Nat.shiftLeft 1 14513) ||| (Nat.shiftLeft 1 20829)), ((Nat.shiftLeft 1 2777) ||| (Nat.shiftLeft 1 20984) ||| (Nat.shiftLeft 1 36037)), 0, ((Nat.shiftLeft 1 5735)), 0, ((Nat.shiftLeft 1 5687) ||| (Nat.shiftLeft 1 5735)), 0, 0, (decodePositions 5 0x92780fd6a1f7103df0052c9), ((Nat.shiftLeft 1 5687)), (decodePositions 17 0x8f8f0fca61d39c397f861bf0ac1a156f0297304d7c088de0e1981ab18324c03a8205554070d00b15), (decodePositions 5 0x9d341301e0e2c40b3381637), ((Nat.shiftLeft 1 12219) ||| (Nat.shiftLeft 1 15998) ||| (Nat.shiftLeft 1 38927)), (decodePositions 6 0x4ea687eb50f18e14b9820dd00f65), ((Nat.shiftLeft 1 27483)), ((Nat.shiftLeft 1 5735) ||| (Nat.shiftLeft 1 14513)), (decodePositions 6 0x488286a920a0460f1781ab181169), ((Nat.shiftLeft 1 5735))], [⟨(some 0), 8613, 2, false, 6405⟩, ⟨(some 1), 13983, 6, false, 6405⟩, ⟨(some 2), 9662, 11, true, 9286⟩, ⟨(some 3), 6789, 14, false, 6117⟩, ⟨(some 4), 6058, 14, false, 1197⟩, ⟨(some 5), 4041, 10, false, 1197⟩, ⟨(some 6), 24279, 10, false, 6117⟩, ⟨(some 7), 29191, 9, true, 9286⟩, ⟨(some 8), 39120, 12, false, 3978⟩, ⟨(some 9), 5089, 4, false, 3378⟩], 0x2049980200c0c2020e66e0098080000080800008000c01480070000000110b006⟩,
    0⟩,
  ⟨⟨8935, 0, []⟩,
    ⟨8935, rawLanesWithFallback 8935 0 #v[((Nat.shiftLeft 1 35143)), 0, 0, ((Nat.shiftLeft 1 35143)), 0, 0, 0, ((Nat.shiftLeft 1 27751)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9650, 11, true, 9306⟩, ⟨(some 7), 29185, 9, true, 9268⟩], 0x100000000001000000100⟩,
    0⟩,
  ⟨⟨8999, 0, []⟩,
    ⟨8999, rawLanesWithFallback 8999 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40244))], [⟨(some 1), 14018, 6, false, 5187⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨9028, 0, []⟩,
    ⟨9028, rawLanesWithFallback 9028 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29940)), 0, 0, ((Nat.shiftLeft 1 29940)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9751, 9, false, 9655⟩, ⟨(some 5), 4139, 0, true, 1359⟩], 0x800000020000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨9042, 0, []⟩,
    ⟨9042, rawLanesWithFallback 9042 0 #v[0, 0, ((Nat.shiftLeft 1 24539) ||| (Nat.shiftLeft 1 29990)), 0, ((Nat.shiftLeft 1 33177)), ((Nat.shiftLeft 1 22873)), 0, ((Nat.shiftLeft 1 19933)), 0, 0, 0, ((Nat.shiftLeft 1 17000) ||| (Nat.shiftLeft 1 24808) ||| (Nat.shiftLeft 1 30199)), ((Nat.shiftLeft 1 17380) ||| (Nat.shiftLeft 1 18592) ||| (Nat.shiftLeft 1 29966)), 0, 0, ((Nat.shiftLeft 1 17000) ||| (Nat.shiftLeft 1 22144) ||| (Nat.shiftLeft 1 39346)), ((Nat.shiftLeft 1 24785)), ((Nat.shiftLeft 1 39346)), 0, 0, ((Nat.shiftLeft 1 22873)), ((Nat.shiftLeft 1 12771)), 0, ((Nat.shiftLeft 1 39346))], [⟨(some 1), 14085, 12, false, 9035⟩, ⟨(some 2), 9747, 0, false, 9747⟩, ⟨(some 3), 6875, 0, false, 6875⟩, ⟨(some 4), 6158, 6, true, 1193⟩, ⟨(some 5), 4149, 0, true, 1193⟩, ⟨(some 6), 24095, 6, false, 6875⟩, ⟨(some 7), 29110, 6, false, 9747⟩, ⟨(some 8), 39039, 13, false, 9035⟩], 0x40000080400000002000844000000030540000000002000000401000009000000⟩,
    0⟩,
  ⟨⟨9055, 0, []⟩,
    ⟨9055, rawLanesWithFallback 9055 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22841)), (decodePositions 5 0x6c9509afa12f14120d00f77), 0, 0, (decodePositions 5 0x6fbc0b3c8130841d9280fa5), 0, 0, 0, 0, ((Nat.shiftLeft 1 4005) ||| (Nat.shiftLeft 1 28604)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 5 0x59e40978a0ec941a658241a), ((Nat.shiftLeft 1 22841))], [⟨(some 0), 8488, 2, false, 6987⟩, ⟨(some 1), 14119, 4, false, 6987⟩, ⟨(some 2), 9798, 8, true, 9294⟩, ⟨(some 4), 6142, 1, true, 883⟩, ⟨(some 5), 4165, 0, true, 883⟩, ⟨(some 7), 29065, 9, true, 9294⟩, ⟨(some 9), 5425, 0, false, 5425⟩], 0x414980000000000000000000000110000000000004a0000002702000000000000⟩,
    0⟩,
  ⟨⟨9066, 0, []⟩,
    ⟨9066, rawLanesWithFallback 9066 0 #v[((Nat.shiftLeft 1 2368) ||| (Nat.shiftLeft 1 4508) ||| (Nat.shiftLeft 1 39963)), ((Nat.shiftLeft 1 33969)), (decodePositions 4 0xf48a1b40026d8041f0), 0, ((Nat.shiftLeft 1 16880) ||| (Nat.shiftLeft 1 34601)), ((Nat.shiftLeft 1 2095)), ((Nat.shiftLeft 1 16880)), 0, ((Nat.shiftLeft 1 2095) ||| (Nat.shiftLeft 1 17484)), ((Nat.shiftLeft 1 16880) ||| (Nat.shiftLeft 1 22383)), 0, 0, 0, ((Nat.shiftLeft 1 1975)), ((Nat.shiftLeft 1 2389) ||| (Nat.shiftLeft 1 15066)), ((Nat.shiftLeft 1 3473)), ((Nat.shiftLeft 1 32121)), ((Nat.shiftLeft 1 17485) ||| (Nat.shiftLeft 1 17510) ||| (Nat.shiftLeft 1 28093)), (decodePositions 4 0xf48a1b400306984db0), ((Nat.shiftLeft 1 8287) ||| (Nat.shiftLeft 1 20717)), 0, ((Nat.shiftLeft 1 22184)), 0, ((Nat.shiftLeft 1 34601))], [⟨(some 0), 8474, 4, true, 946⟩, ⟨(some 1), 14130, 11, true, 12866⟩, ⟨(some 2), 9805, 11, true, 9747⟩, ⟨(some 4), 6137, 1, true, 905⟩, ⟨(some 5), 4173, 0, true, 905⟩, ⟨(some 7), 29086, 13, true, 9747⟩, ⟨(some 8), 39013, 3, true, 1111⟩, ⟨(some 9), 5446, 5, true, 1111⟩], 0x2000020000080980a0200404080801000000002206000010010040800180802600⟩,
    0⟩,
  ⟨⟨9286, 0, []⟩,
    ⟨9286, rawLanesWithFallback 9286 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20354) ||| (Nat.shiftLeft 1 24737)), 0, 0, ((Nat.shiftLeft 1 20354)), ((Nat.shiftLeft 1 37930)), ((Nat.shiftLeft 1 14574) ||| (Nat.shiftLeft 1 24801)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8261, 2, false, 5996⟩, ⟨(some 1), 14320, 9, false, 12928⟩, ⟨(some 3), 6525, 7, false, 1259⟩, ⟨(some 8), 39397, 12, false, 3767⟩, ⟨(some 9), 5740, 5, false, 1495⟩], 0x1200880000000c000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_38_checked : apcqiReplayRows9_38.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_38_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_38 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_38_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
