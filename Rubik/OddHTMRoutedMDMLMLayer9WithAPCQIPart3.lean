module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_3 : List RawMixedReplayRow := [
  ⟨⟨318, 0, []⟩,
    ⟨318, rawLanesWithFallback 318 0 #v[0, 0, 0, ((Nat.shiftLeft 1 33614)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33614)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33614)), 0], [⟨(some 2), 344, 0, false, 344⟩, ⟨(some 4), 271, 11, false, 175⟩, ⟨(some 7), 8352, 4, true, 2070⟩], 0x20000000000000010000000000000000000000000000000000004000000000⟩,
    0⟩,
  ⟨⟨321, 0, []⟩,
    ⟨321, rawLanesWithFallback 321 0 #v[0, ((Nat.shiftLeft 1 14522) ||| (Nat.shiftLeft 1 34517)), 0, 0, 0, ((Nat.shiftLeft 1 2141)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26915)), 0, ((Nat.shiftLeft 1 30936)), ((Nat.shiftLeft 1 2441)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 660, 11, false, 316⟩, ⟨(some 2), 343, 0, false, 343⟩, ⟨(some 5), 22755, 10, false, 7659⟩, ⟨(some 9), 30321, 13, false, 969⟩], 0x2040000002000000000000000000000000100000000001000⟩,
    0⟩,
  ⟨⟨333, 0, []⟩,
    ⟨333, rawLanesWithFallback 333 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 436)), 0, 0, ((Nat.shiftLeft 1 436)), 0, 0, 0, 0, ((Nat.shiftLeft 1 436)), 0, 0, ((Nat.shiftLeft 1 436)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 358, 0, false, 358⟩, ⟨(some 4), 280, 11, false, 184⟩, ⟨(some 7), 8372, 2, false, 6427⟩], 0x2000000080000000000001000000000400000000000000⟩,
    0⟩,
  ⟨⟨335, 0, []⟩,
    ⟨335, rawLanesWithFallback 335 0 #v[((Nat.shiftLeft 1 365) ||| (Nat.shiftLeft 1 17528)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17570)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16175, 2, true, 9657⟩, ⟨(some 3), 245, 11, false, 61⟩, ⟨(some 4), 278, 0, true, 176⟩], 0x80000000000000000030⟩,
    0⟩,
  ⟨⟨343, 0, []⟩,
    ⟨343, rawLanesWithFallback 343 0 #v[0, 0, 0, ((Nat.shiftLeft 1 32992)), 0, 0, 0, 0, 0, (decodePositions 5 0x854a104d20fa6416d281f97), 0, 0, ((Nat.shiftLeft 1 4192)), 0, 0, ((Nat.shiftLeft 1 29419)), ((Nat.shiftLeft 1 32992)), ((Nat.shiftLeft 1 11685) ||| (Nat.shiftLeft 1 33874)), ((Nat.shiftLeft 1 16459)), ((Nat.shiftLeft 1 3097)), ((Nat.shiftLeft 1 20080) ||| (Nat.shiftLeft 1 30436)), 0, 0, ((Nat.shiftLeft 1 29419))], [⟨(some 0), 640, 11, false, 448⟩, ⟨(some 1), 16183, 8, false, 8204⟩, ⟨(some 2), 248, 11, false, 70⟩, ⟨(some 3), 274, 11, false, 182⟩, ⟨(some 7), 8377, 4, true, 1951⟩, ⟨(some 9), 30343, 7, true, 1182⟩], 0x40000000c0040100a00800400000400000002030000000000000020000000000⟩,
    0⟩,
  ⟨⟨352, 0, []⟩,
    ⟨352, rawLanesWithFallback 352 0 #v[((Nat.shiftLeft 1 812) ||| (Nat.shiftLeft 1 15580)), (decodePositions 10 0x48e403bf605ac00a8c8083480eeb00e7601994030d003ab), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6666)), 0, 0, 0, (decodePositions 8 0xe412183182e220367e056140444404238001f), 0, 0, ((Nat.shiftLeft 1 2961)), 0, ((Nat.shiftLeft 1 11448)), 0, 0, 0], [⟨(some 0), 631, 11, true, 343⟩, ⟨(some 1), 16192, 15, false, 6814⟩, ⟨(some 4), 316, 0, false, 316⟩, ⟨(some 5), 22793, 6, true, 6183⟩, ⟨(some 8), 4668, 12, false, 853⟩, ⟨(some 9), 30352, 2, false, 862⟩], 0x40010000000048c00000000400000000000000000000000000313402⟩,
    0⟩,
  ⟨⟨358, 0, []⟩,
    ⟨358, rawLanesWithFallback 358 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13027)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4662, 10, true, 1093⟩], 0x1000000000000000000000000000⟩,
    0⟩,
  ⟨⟨384, 0, []⟩,
    ⟨384, rawLanesWithFallback 384 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20263)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20263)), 0], [⟨(some 3), 400, 0, false, 400⟩, ⟨(some 6), 27744, 5, false, 400⟩], 0x200000000000000000000000008000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨400, 0, []⟩,
    ⟨400, rawLanesWithFallback 400 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37564)), 0, 0, 0], [⟨(some 8), 4481, 10, false, 1991⟩], 0x2000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨432, 0, []⟩,
    ⟨432, rawLanesWithFallback 432 0 #v[0, 0, ((Nat.shiftLeft 1 4)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 548, 11, false, 356⟩], 0x100000000000000000000000000000000000000000800000⟩,
    0⟩,
  ⟨⟨448, 0, []⟩,
    ⟨448, rawLanesWithFallback 448 0 #v[((Nat.shiftLeft 1 2979) ||| (Nat.shiftLeft 1 39676)), (decodePositions 4 0x1073e1da9c344683d3d), ((Nat.shiftLeft 1 15677)), 0, ((Nat.shiftLeft 1 513)), 0, 0, 0, 0, (decodePositions 5 0x3d3d070ea05e0c097580798), 0, ((Nat.shiftLeft 1 15677) ||| (Nat.shiftLeft 1 28877)), ((Nat.shiftLeft 1 2953)), 0, 0, ((Nat.shiftLeft 1 37203)), (decodePositions 4 0x1235022894200e004eb), 0, ((Nat.shiftLeft 1 38308)), 0, ((Nat.shiftLeft 1 29596)), ((Nat.shiftLeft 1 2953)), 0, ((Nat.shiftLeft 1 37203) ||| (Nat.shiftLeft 1 38308))], [⟨(some 0), 535, 11, false, 343⟩, ⟨(some 1), 16288, 10, true, 6814⟩, ⟨(some 2), 467, 11, true, 299⟩, ⟨(some 3), 372, 11, false, 28⟩, ⟨(some 4), 429, 11, false, 165⟩, ⟨(some 5), 22649, 0, true, 6405⟩, ⟨(some 7), 8249, 2, false, 7169⟩, ⟨(some 8), 4523, 10, true, 2121⟩, ⟨(some 9), 30689, 11, true, 1197⟩], 0x24000201000004000000e00400000020048000210000000000000200008112408⟩,
    0⟩,
  ⟨⟨450, 0, []⟩,
    ⟨450, rawLanesWithFallback 450 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3005)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16987)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29881)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 530, 4, true, 162⟩, ⟨(some 8), 4532, 0, true, 2588⟩], 0x100000000000000400000000000000000000200000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_3_checked : apcqiReplayRows9_3.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_3_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_3 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
