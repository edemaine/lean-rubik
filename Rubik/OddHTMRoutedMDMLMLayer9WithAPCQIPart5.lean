module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_5 : List RawMixedReplayRow := [
  ⟨⟨780, 0, []⟩,
    ⟨780, rawLanesWithFallback 780 0 #v[0, ((Nat.shiftLeft 1 2460)), ((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 26974)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 814)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39560)), 0, ((Nat.shiftLeft 1 5279)), 0, 0, 0, ((Nat.shiftLeft 1 26374)), 0, 0], [⟨(some 2), 4149, 0, true, 1193⟩, ⟨(some 3), 4976, 0, true, 1358⟩, ⟨(some 7), 6158, 6, true, 1193⟩, ⟨(some 9), 32700, 6, true, 791⟩], 0x2000000000000400020000000000000000080000000000000000002004000⟩,
    0⟩,
  ⟨⟨791, 0, []⟩,
    ⟨791, rawLanesWithFallback 791 0 #v[((Nat.shiftLeft 1 14163)), 0, 0, ((Nat.shiftLeft 1 218) ||| (Nat.shiftLeft 1 28443) ||| (Nat.shiftLeft 1 30327)), ((Nat.shiftLeft 1 4087) ||| (Nat.shiftLeft 1 6627)), 0, ((Nat.shiftLeft 1 2388)), 0, 0, ((Nat.shiftLeft 1 1207)), 0, ((Nat.shiftLeft 1 2388) ||| (Nat.shiftLeft 1 31683)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15682)), 0], [⟨(some 0), 796, 10, false, 316⟩, ⟨(some 1), 15191, 11, false, 969⟩, ⟨(some 2), 4134, 6, false, 1230⟩, ⟨(some 4), 1623, 0, true, 1427⟩, ⟨(some 7), 6163, 0, false, 6163⟩, ⟨(some 8), 1343, 0, false, 1343⟩], 0x800000000000000000000000000000410000800000008000012040c00000002⟩,
    0⟩,
  ⟨⟨815, 0, []⟩,
    ⟨815, rawLanesWithFallback 815 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 783)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32735, 15, true, 9657⟩], 0x40000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨848, 0, []⟩,
    ⟨848, rawLanesWithFallback 848 0 #v[0, ((Nat.shiftLeft 1 2953)), ((Nat.shiftLeft 1 2954) ||| (Nat.shiftLeft 1 7687)), 0, ((Nat.shiftLeft 1 14048)), 0, ((Nat.shiftLeft 1 10562) ||| (Nat.shiftLeft 1 34874)), ((Nat.shiftLeft 1 28849)), 0, ((Nat.shiftLeft 1 762) ||| (Nat.shiftLeft 1 2953)), 0, ((Nat.shiftLeft 1 762)), ((Nat.shiftLeft 1 1112) ||| (Nat.shiftLeft 1 16713)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 762) ||| (Nat.shiftLeft 1 20199)), 0, ((Nat.shiftLeft 1 2954) ||| (Nat.shiftLeft 1 18483))], [⟨(some 0), 853, 0, false, 853⟩, ⟨(some 1), 15248, 11, false, 862⟩, ⟨(some 4), 2051, 0, true, 1815⟩, ⟨(some 7), 5930, 8, false, 969⟩, ⟨(some 8), 1197, 0, false, 1197⟩, ⟨(some 9), 32552, 6, false, 2121⟩], 0x408000010000000000000000000000100004002010004000180002000080200000⟩,
    0⟩,
  ⟨⟨853, 0, []⟩,
    ⟨853, rawLanesWithFallback 853 0 #v[0, ((Nat.shiftLeft 1 981)), (decodePositions 4 0xca260aa54082800b17), ((Nat.shiftLeft 1 758) ||| (Nat.shiftLeft 1 826) ||| (Nat.shiftLeft 1 40179)), 0, 0, ((Nat.shiftLeft 1 4608) ||| (Nat.shiftLeft 1 22902)), 0, ((Nat.shiftLeft 1 7186) ||| (Nat.shiftLeft 1 22982) ||| (Nat.shiftLeft 1 39472)), ((Nat.shiftLeft 1 388) ||| (Nat.shiftLeft 1 26220)), 0, ((Nat.shiftLeft 1 2839)), ((Nat.shiftLeft 1 2758) ||| (Nat.shiftLeft 1 26220)), 0, (decodePositions 5 0x9c30137ae1df9c315b045de), ((Nat.shiftLeft 1 35397)), 0, ((Nat.shiftLeft 1 396) ||| (Nat.shiftLeft 1 4608) ||| (Nat.shiftLeft 1 25875)), (decodePositions 4 0x11be8236803dc486513), ((Nat.shiftLeft 1 979) ||| (Nat.shiftLeft 1 1007)), 0, 0, 0, ((Nat.shiftLeft 1 4176) ||| (Nat.shiftLeft 1 31636))], [⟨(some 0), 848, 0, false, 848⟩, ⟨(some 1), 15253, 12, false, 352⟩, ⟨(some 5), 21039, 13, false, 6323⟩, ⟨(some 8), 1193, 0, false, 1193⟩, ⟨(some 9), 32557, 12, true, 2039⟩], 0xc000000000040481a02000401900002004000030060200180000000c0081001000⟩,
    0⟩,
  ⟨⟨862, 0, []⟩,
    ⟨862, rawLanesWithFallback 862 0 #v[0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 1268) ||| (Nat.shiftLeft 1 3660)), ((Nat.shiftLeft 1 16420) ||| (Nat.shiftLeft 1 26471) ||| (Nat.shiftLeft 1 31350)), ((Nat.shiftLeft 1 4080) ||| (Nat.shiftLeft 1 39031)), ((Nat.shiftLeft 1 15150)), ((Nat.shiftLeft 1 36919)), ((Nat.shiftLeft 1 16420) ||| (Nat.shiftLeft 1 19177)), 0, 0, 0, ((Nat.shiftLeft 1 15870) ||| (Nat.shiftLeft 1 19373)), ((Nat.shiftLeft 1 2842) ||| (Nat.shiftLeft 1 18044) ||| (Nat.shiftLeft 1 31350)), ((Nat.shiftLeft 1 31350)), ((Nat.shiftLeft 1 19373)), ((Nat.shiftLeft 1 31349) ||| (Nat.shiftLeft 1 32827)), ((Nat.shiftLeft 1 2842) ||| (Nat.shiftLeft 1 18044)), ((Nat.shiftLeft 1 36919)), ((Nat.shiftLeft 1 19105)), (decodePositions 4 0x9340119f01d9700b1a), 0, 0, ((Nat.shiftLeft 1 3660)), ((Nat.shiftLeft 1 15226)), 0], [⟨(some 0), 845, 4, false, 352⟩, ⟨(some 1), 15262, 11, false, 848⟩, ⟨(some 2), 3687, 13, false, 1475⟩, ⟨(some 7), 5946, 5, true, 791⟩, ⟨(some 8), 1182, 0, false, 1182⟩, ⟨(some 9), 32566, 13, false, 6797⟩], 0x11000000018180200880500100400804810000000008108000440980101000⟩,
    0⟩,
  ⟨⟨874, 0, []⟩,
    ⟨874, rawLanesWithFallback 874 0 #v[0, 0, 0, ((Nat.shiftLeft 1 2186)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2186)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2186) ||| (Nat.shiftLeft 1 24847)), ((Nat.shiftLeft 1 2186) ||| (Nat.shiftLeft 1 24847)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2186)), ((Nat.shiftLeft 1 24847)), 0, ((Nat.shiftLeft 1 2186)), 0], [⟨(some 2), 3631, 7, false, 2996⟩, ⟨(some 7), 5884, 5, false, 1449⟩], 0x400000080100000000000002004000000000000080000000000020000000000⟩,
    0⟩,
  ⟨⟨878, 0, []⟩,
    ⟨878, rawLanesWithFallback 878 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11330)), 0, 0, ((Nat.shiftLeft 1 25096)), ((Nat.shiftLeft 1 22507)), 0, ((Nat.shiftLeft 1 13267) ||| (Nat.shiftLeft 1 37698)), 0, ((Nat.shiftLeft 1 37715)), ((Nat.shiftLeft 1 10592)), 0, 0, 0, ((Nat.shiftLeft 1 22507)), 0, 0, ((Nat.shiftLeft 1 13267) ||| (Nat.shiftLeft 1 37698)), 0, ((Nat.shiftLeft 1 22507))], [⟨(some 1), 15278, 9, false, 1138⟩, ⟨(some 2), 3644, 0, true, 2996⟩, ⟨(some 3), 4829, 0, true, 3507⟩, ⟨(some 4), 2087, 10, false, 1383⟩, ⟨(some 6), 26054, 6, false, 1987⟩, ⟨(some 8), 1120, 0, false, 1120⟩, ⟨(some 9), 32534, 9, false, 1303⟩], 0x40002020000000400000000080008000048000040800000000200000000000000⟩,
    0⟩,
  ⟨⟨880, 0, []⟩,
    ⟨880, rawLanesWithFallback 880 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15566)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15280, 11, false, 1144⟩], 0x40000000000000000000000⟩,
    0⟩,
  ⟨⟨883, 0, []⟩,
    ⟨883, rawLanesWithFallback 883 0 #v[(decodePositions 5 0x787c0ee000f6e0163d803d8), ((Nat.shiftLeft 1 6872)), 0, ((Nat.shiftLeft 1 250)), 0, ((Nat.shiftLeft 1 1795)), ((Nat.shiftLeft 1 16861) ||| (Nat.shiftLeft 1 17141) ||| (Nat.shiftLeft 1 27264)), ((Nat.shiftLeft 1 18436)), ((Nat.shiftLeft 1 17220)), ((Nat.shiftLeft 1 16868) ||| (Nat.shiftLeft 1 22639)), ((Nat.shiftLeft 1 984) ||| (Nat.shiftLeft 1 18436) ||| (Nat.shiftLeft 1 30464)), ((Nat.shiftLeft 1 16114) ||| (Nat.shiftLeft 1 22639)), ((Nat.shiftLeft 1 16114) ||| (Nat.shiftLeft 1 28338) ||| (Nat.shiftLeft 1 35843)), 0, ((Nat.shiftLeft 1 14480) ||| (Nat.shiftLeft 1 15463) ||| (Nat.shiftLeft 1 15524)), 0, ((Nat.shiftLeft 1 36077)), 0, 0, ((Nat.shiftLeft 1 984) ||| (Nat.shiftLeft 1 6455) ||| (Nat.shiftLeft 1 18436)), ((Nat.shiftLeft 1 984)), ((Nat.shiftLeft 1 17032)), ((Nat.shiftLeft 1 353) ||| (Nat.shiftLeft 1 984)), ((Nat.shiftLeft 1 16114) ||| (Nat.shiftLeft 1 27264) ||| (Nat.shiftLeft 1 34063))], [⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩, ⟨(some 2), 3624, 0, false, 3624⟩, ⟨(some 3), 4837, 10, false, 883⟩, ⟨(some 4), 2076, 0, false, 2076⟩, ⟨(some 5), 21067, 1, true, 6310⟩, ⟨(some 6), 26059, 1, true, 5854⟩, ⟨(some 8), 1111, 0, false, 1111⟩, ⟨(some 9), 32539, 3, false, 1111⟩], 0x1c02100808045000000200000818000100200b0480100100880800000800200214⟩,
    0⟩,
  ⟨⟨899, 0, []⟩,
    ⟨899, rawLanesWithFallback 899 0 #v[((Nat.shiftLeft 1 28613)), 0, ((Nat.shiftLeft 1 34656)), 0, 0, 0, 0, ((Nat.shiftLeft 1 579)), 0, ((Nat.shiftLeft 1 820) ||| (Nat.shiftLeft 1 15228) ||| (Nat.shiftLeft 1 35027)), ((Nat.shiftLeft 1 28613)), 0, ((Nat.shiftLeft 1 820)), 0, 0, ((Nat.shiftLeft 1 820)), ((Nat.shiftLeft 1 100)), 0, ((Nat.shiftLeft 1 10065)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1421))], [⟨(some 0), 927, 0, false, 927⟩, ⟨(some 1), 15299, 11, false, 999⟩, ⟨(some 2), 3660, 6, false, 756⟩, ⟨(some 3), 4869, 10, true, 1857⟩, ⟨(some 8), 1099, 0, false, 1099⟩], 0x4000000000000080000200400000002000040030004000000000000001000008⟩,
    0⟩,
  ⟨⟨903, 0, []⟩,
    ⟨903, rawLanesWithFallback 903 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1144)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32581, 4, false, 6356⟩], 0x2000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_5_checked : apcqiReplayRows9_5.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_5_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_5 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
