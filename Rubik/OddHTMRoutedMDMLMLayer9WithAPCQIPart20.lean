module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_20 : List RawMixedReplayRow := [
  ⟨⟨2275, 0, []⟩,
    ⟨2275, rawLanesWithFallback 2275 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28422)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 31315, 12, true, 3767⟩], 0x10000000000000000000⟩,
    0⟩,
  ⟨⟨2281, 0, []⟩,
    ⟨2281, rawLanesWithFallback 2281 0 #v[0, ((Nat.shiftLeft 1 15351)), ((Nat.shiftLeft 1 14104) ||| (Nat.shiftLeft 1 36891)), 0, ((Nat.shiftLeft 1 2971)), (decodePositions 5 0x96de0ea321cec037c680dd5), ((Nat.shiftLeft 1 7126) ||| (Nat.shiftLeft 1 15333) ||| (Nat.shiftLeft 1 34351)), 0, (decodePositions 11 0x25b784a5b075190e7601be3427ff84069073500be7406ea8076f), ((Nat.shiftLeft 1 3935) ||| (Nat.shiftLeft 1 20565)), ((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 8570)), ((Nat.shiftLeft 1 11110)), ((Nat.shiftLeft 1 4533) ||| (Nat.shiftLeft 1 34351)), (decodePositions 7 0x25eb44bbc075190df1a058cc06ea80d10), ((Nat.shiftLeft 1 8570) ||| (Nat.shiftLeft 1 18700)), ((Nat.shiftLeft 1 1418) ||| (Nat.shiftLeft 1 28541) ||| (Nat.shiftLeft 1 34351)), 0, ((Nat.shiftLeft 1 6549) ||| (Nat.shiftLeft 1 40069)), (decodePositions 4 0x1390a0efdc154f811b5), ((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 8570) ||| (Nat.shiftLeft 1 38776)), 0, ((Nat.shiftLeft 1 33906) ||| (Nat.shiftLeft 1 40069)), (decodePositions 7 0x25b7846aa075190df1a058cc06ea80d10), ((Nat.shiftLeft 1 23506))], [⟨(some 0), 4461, 10, true, 1978⟩, ⟨(some 2), 2232, 0, false, 2232⟩, ⟨(some 3), 2736, 10, false, 2281⟩, ⟨(some 4), 2760, 0, false, 2760⟩, ⟨(some 5), 23161, 1, false, 5622⟩, ⟨(some 6), 25321, 8, false, 2281⟩, ⟨(some 7), 5167, 0, false, 5167⟩, ⟨(some 8), 2587, 0, false, 2587⟩, ⟨(some 9), 31105, 3, false, 2587⟩], 0x81088a0000044280c000007008a1118010008028622000140110400000c008000⟩,
    0⟩,
  ⟨⟨2348, 0, []⟩,
    ⟨2348, rawLanesWithFallback 2348 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 40072)), 0, 0, 0, 0, ((Nat.shiftLeft 1 40072)), 0, ((Nat.shiftLeft 1 16924)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11221)), 0, 0, 0, 0, 0], [⟨(some 3), 2701, 10, false, 956⟩, ⟨(some 6), 25388, 11, true, 956⟩, ⟨(some 8), 2522, 6, false, 318⟩, ⟨(some 9), 31149, 1, true, 6093⟩], 0x2000000000000000000020002000000000000020000000000000⟩,
    0⟩,
  ⟨⟨2351, 0, []⟩,
    ⟨2351, rawLanesWithFallback 2351 0 #v[0, 0, 0, ((Nat.shiftLeft 1 5403) ||| (Nat.shiftLeft 1 32787)), 0, ((Nat.shiftLeft 1 5403)), 0, ((Nat.shiftLeft 1 7672)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1181) ||| (Nat.shiftLeft 1 1827)), 0, ((Nat.shiftLeft 1 11222)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1083)), ((Nat.shiftLeft 1 2535))], [⟨(some 0), 4516, 10, true, 202⟩, ⟨(some 3), 2703, 10, false, 959⟩, ⟨(some 6), 25391, 11, true, 959⟩, ⟨(some 9), 31147, 1, true, 6286⟩], 0x4008000000000000000000004000002000000000000200000800090000000000⟩,
    0⟩,
  ⟨⟨2356, 0, []⟩,
    ⟨2356, rawLanesWithFallback 2356 0 #v[0, ((Nat.shiftLeft 1 5595)), ((Nat.shiftLeft 1 9793) ||| (Nat.shiftLeft 1 25249)), ((Nat.shiftLeft 1 14493) ||| (Nat.shiftLeft 1 25969)), ((Nat.shiftLeft 1 9793) ||| (Nat.shiftLeft 1 22746) ||| (Nat.shiftLeft 1 31489)), 0, ((Nat.shiftLeft 1 5595) ||| (Nat.shiftLeft 1 34260)), ((Nat.shiftLeft 1 6184)), 0, ((Nat.shiftLeft 1 31489)), 0, ((Nat.shiftLeft 1 15544) ||| (Nat.shiftLeft 1 28479)), ((Nat.shiftLeft 1 9793) ||| (Nat.shiftLeft 1 34260)), 0, 0, ((Nat.shiftLeft 1 9793) ||| (Nat.shiftLeft 1 17160)), ((Nat.shiftLeft 1 6184)), 0, 0, ((Nat.shiftLeft 1 17263) ||| (Nat.shiftLeft 1 37921) ||| (Nat.shiftLeft 1 38499)), 0, 0, 0, ((Nat.shiftLeft 1 22761) ||| (Nat.shiftLeft 1 28479))], [⟨(some 0), 4511, 0, true, 2721⟩, ⟨(some 1), 17488, 6, false, 12329⟩, ⟨(some 3), 2643, 15, false, 2070⟩, ⟨(some 6), 25396, 8, false, 1945⟩, ⟨(some 8), 2615, 10, true, 2361⟩, ⟨(some 9), 31168, 13, false, 6040⟩], 0x40000000000c0800000002104000004104200010000000500000280c0084200000⟩,
    0⟩,
  ⟨⟨2358, 0, []⟩,
    ⟨2358, rawLanesWithFallback 2358 0 #v[0, 0, ((Nat.shiftLeft 1 2526) ||| (Nat.shiftLeft 1 32829)), 0, ((Nat.shiftLeft 1 17133) ||| (Nat.shiftLeft 1 32829)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32829)), 0, 0, 0, ((Nat.shiftLeft 1 32829)), 0, 0], [⟨(some 9), 31160, 9, false, 2015⟩], 0x2000000000020000000000000000000000000000000000040000100000000⟩,
    0⟩,
  ⟨⟨2361, 0, []⟩,
    ⟨2361, rawLanesWithFallback 2361 0 #v[0, (decodePositions 4 0x107d41c6681fab0371f), ((Nat.shiftLeft 1 14111)), 0, (decodePositions 4 0x12e8620be83d588019c), 0, 0, 0, 0, ((Nat.shiftLeft 1 1516)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19383) ||| (Nat.shiftLeft 1 24899)), 0, ((Nat.shiftLeft 1 5016) ||| (Nat.shiftLeft 1 14111)), ((Nat.shiftLeft 1 14111)), ((Nat.shiftLeft 1 28493)), 0, ((Nat.shiftLeft 1 11497)), ((Nat.shiftLeft 1 11177)), ((Nat.shiftLeft 1 14353))], [⟨(some 1), 17479, 3, true, 7397⟩, ⟨(some 3), 2650, 15, false, 1422⟩, ⟨(some 4), 2866, 14, false, 2663⟩, ⟨(some 5), 23241, 10, false, 7785⟩, ⟨(some 7), 5235, 8, true, 2143⟩, ⟨(some 8), 2604, 0, false, 2604⟩, ⟨(some 9), 31159, 8, false, 5217⟩], 0x80040080004000430000080800000000000001000000000000032000100208000⟩,
    0⟩,
  ⟨⟨2373, 0, []⟩,
    ⟨2373, rawLanesWithFallback 2373 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16984)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17494, 14, false, 6781⟩], 0x2000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2382, 0, []⟩,
    ⟨2382, rawLanesWithFallback 2382 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4875)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4481, 10, false, 1991⟩], 0x200000000000⟩,
    0⟩,
  ⟨⟨2541, 0, []⟩,
    ⟨2541, rawLanesWithFallback 2541 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21133)), 0, ((Nat.shiftLeft 1 21133)), 0, 0, ((Nat.shiftLeft 1 5317) ||| (Nat.shiftLeft 1 21133)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21133)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4801, 10, false, 162⟩, ⟨(some 4), 2628, 10, false, 1825⟩], 0x800000000000000220000000100000400000000⟩,
    0⟩,
  ⟨⟨2577, 0, []⟩,
    ⟨2577, rawLanesWithFallback 2577 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26597)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17667, 9, true, 6211⟩], 0x1000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2587, 0, []⟩,
    ⟨2587, rawLanesWithFallback 2587 0 #v[((Nat.shiftLeft 1 4488)), ((Nat.shiftLeft 1 3860) ||| (Nat.shiftLeft 1 11434)), (decodePositions 6 0x42d087d150936e0afcc078a00c19), (decodePositions 15 0x1f810393186bc40d53c1275c1e3983bf0064b80bdc4167701cda0344a0537801ca80162), 0, 0, ((Nat.shiftLeft 1 11251) ||| (Nat.shiftLeft 1 17211)), 0, (decodePositions 6 0x48bd07cef093ae05414041f0075e), 0, 0, (decodePositions 6 0x3e8a844560848c0b858060c8058a), ((Nat.shiftLeft 1 16150)), ((Nat.shiftLeft 1 1886) ||| (Nat.shiftLeft 1 25319) ||| (Nat.shiftLeft 1 32485)), ((Nat.shiftLeft 1 16293)), ((Nat.shiftLeft 1 16321) ||| (Nat.shiftLeft 1 27841)), ((Nat.shiftLeft 1 2691) ||| (Nat.shiftLeft 1 6089)), ((Nat.shiftLeft 1 1350) ||| (Nat.shiftLeft 1 11251) ||| (Nat.shiftLeft 1 11434)), (decodePositions 5 0x799b0856c10918200181a35), ((Nat.shiftLeft 1 19808) ||| (Nat.shiftLeft 1 33993)), 0, ((Nat.shiftLeft 1 1350) ||| (Nat.shiftLeft 1 11251)), 0, 0], [⟨(some 0), 4875, 10, false, 165⟩, ⟨(some 1), 17687, 5, true, 6405⟩, ⟨(some 2), 2604, 0, false, 2604⟩, ⟨(some 3), 2624, 10, false, 1111⟩, ⟨(some 4), 2536, 10, false, 1828⟩, ⟨(some 6), 25627, 2, false, 1312⟩, ⟨(some 7), 5327, 11, false, 5217⟩, ⟨(some 8), 2281, 0, false, 2281⟩, ⟨(some 9), 31367, 8, false, 19833⟩], 0x1400004202c14000211080180400c700000000a00080000000c2dc2208002⟩,
    0⟩
]

private theorem apcqiReplayRows9_20_checked : apcqiReplayRows9_20.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_20_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_20 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_20_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
