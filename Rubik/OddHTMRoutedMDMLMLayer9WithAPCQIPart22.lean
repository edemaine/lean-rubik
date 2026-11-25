module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_22 : List RawMixedReplayRow := [
  ⟨⟨2840, 0, []⟩,
    ⟨2840, rawLanesWithFallback 2840 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 31804)), ((Nat.shiftLeft 1 11081) ||| (Nat.shiftLeft 1 11201)), 0, 0, ((Nat.shiftLeft 1 281)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11201)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11201)), 0], [⟨(some 0), 4621, 10, true, 1436⟩, ⟨(some 1), 17961, 8, false, 7751⟩, ⟨(some 2), 2387, 0, false, 2387⟩, ⟨(some 3), 2168, 13, true, 43⟩, ⟨(some 4), 2723, 0, false, 2723⟩], 0x20000000000000001000000000000000000000200000000a00200000000000⟩,
    0⟩,
  ⟨⟨2905, 0, []⟩,
    ⟨2905, rawLanesWithFallback 2905 0 #v[0, ((Nat.shiftLeft 1 9433) ||| (Nat.shiftLeft 1 23989) ||| (Nat.shiftLeft 1 39475)), (decodePositions 7 0x268cc4c3d091a80e1de1c07c2eda80cf1), 0, ((Nat.shiftLeft 1 3313) ||| (Nat.shiftLeft 1 24451) ||| (Nat.shiftLeft 1 39475)), 0, ((Nat.shiftLeft 1 37829)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37829) ||| (Nat.shiftLeft 1 39389)), 0, 0, 0, ((Nat.shiftLeft 1 9514)), 0, ((Nat.shiftLeft 1 11455) ||| (Nat.shiftLeft 1 17626) ||| (Nat.shiftLeft 1 37288)), (decodePositions 5 0x6d64089b4102140be580cf1), ((Nat.shiftLeft 1 29053)), ((Nat.shiftLeft 1 29053)), ((Nat.shiftLeft 1 27754)), 0, ((Nat.shiftLeft 1 17626) ||| (Nat.shiftLeft 1 24470) ||| (Nat.shiftLeft 1 26575))], [⟨(some 1), 18385, 9, false, 5516⟩, ⟨(some 2), 3396, 10, false, 918⟩, ⟨(some 3), 3517, 10, false, 2143⟩, ⟨(some 4), 3042, 5, true, 1182⟩, ⟨(some 5), 20215, 2, true, 1182⟩, ⟨(some 7), 7225, 13, false, 918⟩, ⟨(some 8), 1475, 0, false, 1475⟩, ⟨(some 9), 33385, 12, false, 5516⟩], 0x2800004040011090120004000000000008800000000000080001440001a114000⟩,
    0⟩,
  ⟨⟨2996, 0, []⟩,
    ⟨2996, rawLanesWithFallback 2996 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30387)), 0, 0], [⟨(some 0), 3624, 0, false, 3624⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3020, 0, []⟩,
    ⟨3020, rawLanesWithFallback 3020 0 #v[0, ((Nat.shiftLeft 1 3961)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 33284, 2, false, 7652⟩], 0x200000⟩,
    0⟩,
  ⟨⟨3023, 0, []⟩,
    ⟨3023, rawLanesWithFallback 3023 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25781)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 7343, 13, false, 5255⟩], 0x80000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3094, 0, []⟩,
    ⟨3094, rawLanesWithFallback 3094 0 #v[(decodePositions 7 0x1c4641c1882e6b051f0087b8093b00d2f), 0, ((Nat.shiftLeft 1 13251) ||| (Nat.shiftLeft 1 28562)), (decodePositions 14 0x4892086460fac61e96c391c870dc092320d1340fd08133e01fba0301c04be8077e), ((Nat.shiftLeft 1 2559) ||| (Nat.shiftLeft 1 6844)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3783) ||| (Nat.shiftLeft 1 6181)), (decodePositions 5 0x864609586099a4110001845), 0, ((Nat.shiftLeft 1 28562)), ((Nat.shiftLeft 1 4061) ||| (Nat.shiftLeft 1 6213)), (decodePositions 5 0x85a60e23208404099701027), ((Nat.shiftLeft 1 13251)), 0, 0, ((Nat.shiftLeft 1 25763)), ((Nat.shiftLeft 1 33549) ||| (Nat.shiftLeft 1 33569)), (decodePositions 7 0x20c343c98071190ab9a125c0175c81c02), ((Nat.shiftLeft 1 6181)), (decodePositions 4 0x1033c1b1bc12d380fdd), ((Nat.shiftLeft 1 2559) ||| (Nat.shiftLeft 1 6181) ||| (Nat.shiftLeft 1 6844))], [⟨(some 0), 3773, 10, true, 165⟩, ⟨(some 1), 18215, 3, false, 6405⟩, ⟨(some 2), 2998, 7, false, 33⟩, ⟨(some 3), 3375, 10, false, 946⟩, ⟨(some 4), 3591, 10, false, 2121⟩, ⟨(some 5), 20370, 12, true, 343⟩, ⟨(some 6), 28290, 2, true, 7729⟩, ⟨(some 7), 7414, 13, false, 7397⟩, ⟨(some 8), 1886, 0, false, 1886⟩, ⟨(some 9), 33333, 13, false, 6113⟩], 0xb01818085640248000000002108a0220000181a4000000000000408e4c8400026a⟩,
    0⟩,
  ⟨⟨3378, 0, []⟩,
    ⟨3378, rawLanesWithFallback 3378 0 #v[0, ((Nat.shiftLeft 1 14989)), ((Nat.shiftLeft 1 22801)), (decodePositions 6 0x34e08491f0672a0c424078480ea7), 0, (decodePositions 4 0x12bfe1a7042566845eb), (decodePositions 6 0x3e048713c08bb2109fc210a03a8d), 0, (decodePositions 4 0x12be21fd6424448456d), 0, (decodePositions 4 0x122780d4d01a84026e2), 0, ((Nat.shiftLeft 1 2763)), ((Nat.shiftLeft 1 18719) ||| (Nat.shiftLeft 1 19149) ||| (Nat.shiftLeft 1 27073)), (decodePositions 5 0x913c09458107b013710077c), 0, 0, 0, 0, (decodePositions 4 0x923e03c2405340093d), 0, ((Nat.shiftLeft 1 9178)), (decodePositions 5 0x488908ada0d42018fe0077c), ((Nat.shiftLeft 1 2763))], [⟨(some 0), 3962, 4, false, 150⟩, ⟨(some 1), 18500, 2, false, 8929⟩, ⟨(some 2), 3594, 5, false, 1182⟩, ⟨(some 3), 3085, 10, false, 1303⟩, ⟨(some 6), 28582, 15, false, 1303⟩, ⟨(some 8), 1978, 0, false, 1978⟩, ⟨(some 9), 33619, 1, false, 1978⟩], 0x4a0004000c040000000000180142002000808000100008190b000c0d00200000⟩,
    0⟩,
  ⟨⟨3387, 0, []⟩,
    ⟨3387, rawLanesWithFallback 3387 0 #v[((Nat.shiftLeft 1 13991)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13991)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13991)), 0, ((Nat.shiftLeft 1 13991)), 0], [⟨(some 6), 28617, 5, false, 6155⟩, ⟨(some 9), 33687, 12, true, 6281⟩], 0x200000800000000000000000000000000000000000000020000000000000400⟩,
    0⟩,
  ⟨⟨3388, 0, []⟩,
    ⟨3388, rawLanesWithFallback 3388 0 #v[((Nat.shiftLeft 1 24422)), 0, 0, ((Nat.shiftLeft 1 24422)), 0, 0, 0, ((Nat.shiftLeft 1 24422)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3526, 14, true, 1089⟩, ⟨(some 3), 3039, 10, false, 2025⟩], 0x100000000001000000010⟩,
    0⟩,
  ⟨⟨3389, 0, []⟩,
    ⟨3389, rawLanesWithFallback 3389 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5619)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3580)), ((Nat.shiftLeft 1 5619)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3527, 10, false, 1353⟩, ⟨(some 3), 3038, 10, false, 1952⟩, ⟨(some 8), 1951, 0, false, 1951⟩], 0x1040000000000000000000000100000000000000000000⟩,
    0⟩,
  ⟨⟨3405, 0, []⟩,
    ⟨3405, rawLanesWithFallback 3405 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18695)), 0, ((Nat.shiftLeft 1 18695)), 0, 0, 0, ((Nat.shiftLeft 1 18695)), 0, ((Nat.shiftLeft 1 18695)), 0, 0, 0, ((Nat.shiftLeft 1 18695)), 0, ((Nat.shiftLeft 1 18695))], [⟨(some 2), 3507, 0, false, 3507⟩, ⟨(some 3), 3028, 14, true, 1093⟩, ⟨(some 7), 7725, 11, true, 6401⟩], 0x200000800000000008000001000000000020000040000000000000000000000000⟩,
    0⟩,
  ⟨⟨3407, 0, []⟩,
    ⟨3407, rawLanesWithFallback 3407 0 #v[0, 0, 0, ((Nat.shiftLeft 1 913)), 0, 0, ((Nat.shiftLeft 1 9123) ||| (Nat.shiftLeft 1 34841)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4060, 10, false, 387⟩, ⟨(some 1), 18526, 7, false, 5337⟩, ⟨(some 3), 3026, 10, false, 1230⟩], 0x180000002000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_22_checked : apcqiReplayRows9_22.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_22_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_22 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_22_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
