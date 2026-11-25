module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_6 : List RawMixedReplayRow := [
  ⟨⟨905, 0, []⟩,
    ⟨905, rawLanesWithFallback 905 0 #v[0, 0, ((Nat.shiftLeft 1 37177)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6982)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37177)), 0, 0, 0, 0, 0], [⟨(some 0), 918, 0, false, 918⟩, ⟨(some 8), 1093, 0, false, 1093⟩], 0x80000000000000000400000000000000000000000000800000⟩,
    0⟩,
  ⟨⟨908, 0, []⟩,
    ⟨908, rawLanesWithFallback 908 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26167)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1380)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26167)), 0], [⟨(some 0), 912, 3, false, 43⟩, ⟨(some 8), 1089, 0, false, 1089⟩], 0x8000000000000000000000000000400000000000000000100000000000000⟩,
    0⟩,
  ⟨⟨918, 0, []⟩,
    ⟨918, rawLanesWithFallback 918 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6736)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 905, 0, false, 905⟩], 0x10000000000000000000000000⟩,
    0⟩,
  ⟨⟨923, 0, []⟩,
    ⟨923, rawLanesWithFallback 923 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1286) ||| (Nat.shiftLeft 1 8715)), 0, ((Nat.shiftLeft 1 1291) ||| (Nat.shiftLeft 1 8722)), 0, ((Nat.shiftLeft 1 1273)), 0, ((Nat.shiftLeft 1 1286)), 0, 0, ((Nat.shiftLeft 1 8722)), ((Nat.shiftLeft 1 1273)), 0, (decodePositions 5 0x641b073f60882c028580506), ((Nat.shiftLeft 1 1273)), ((Nat.shiftLeft 1 1286) ||| (Nat.shiftLeft 1 8715))], [⟨(some 3), 4808, 15, false, 754⟩, ⟨(some 4), 2144, 10, true, 1987⟩, ⟨(some 5), 21089, 1, true, 6401⟩, ⟨(some 8), 1164, 0, false, 1164⟩], 0x80081200000400400000004000010000060000100000000000000000000000000⟩,
    0⟩,
  ⟨⟨927, 0, []⟩,
    ⟨927, rawLanesWithFallback 927 0 #v[0, 0, ((Nat.shiftLeft 1 14329)), ((Nat.shiftLeft 1 1127)), ((Nat.shiftLeft 1 563)), 0, ((Nat.shiftLeft 1 8474)), ((Nat.shiftLeft 1 4163)), 0, ((Nat.shiftLeft 1 14977)), 0, ((Nat.shiftLeft 1 34666)), 0, 0, ((Nat.shiftLeft 1 1127)), 0, 0, ((Nat.shiftLeft 1 15203) ||| (Nat.shiftLeft 1 39297)), ((Nat.shiftLeft 1 8474) ||| (Nat.shiftLeft 1 14087)), 0, 0, ((Nat.shiftLeft 1 26598)), 0, 0], [⟨(some 0), 899, 0, false, 899⟩, ⟨(some 1), 15327, 11, false, 1427⟩, ⟨(some 2), 3711, 7, false, 2243⟩, ⟨(some 4), 2158, 0, false, 2158⟩, ⟨(some 5), 21073, 12, true, 1303⟩, ⟨(some 8), 1175, 0, false, 1175⟩], 0x200000001102100000002000000040000200000101000020001001000000⟩,
    0⟩,
  ⟨⟨932, 0, []⟩,
    ⟨932, rawLanesWithFallback 932 0 #v[0, ((Nat.shiftLeft 1 4729)), 0, 0, ((Nat.shiftLeft 1 16211)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12520)), 0, ((Nat.shiftLeft 1 5089)), 0, 0, 0, ((Nat.shiftLeft 1 15693)), 0, 0, 0, ((Nat.shiftLeft 1 769)), 0], [⟨(some 0), 888, 4, true, 70⟩, ⟨(some 1), 15332, 11, false, 1436⟩, ⟨(some 4), 2153, 10, false, 2103⟩, ⟨(some 8), 1162, 0, false, 1162⟩, ⟨(some 9), 32615, 13, false, 6095⟩], 0x8000000008000000000008000004000000000000000000020000000200000⟩,
    0⟩,
  ⟨⟨933, 0, []⟩,
    ⟨933, rawLanesWithFallback 933 0 #v[0, ((Nat.shiftLeft 1 1322)), 0, 0, ((Nat.shiftLeft 1 1322)), ((Nat.shiftLeft 1 1219)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12681)), 0, 0, 0, 0, 0], [⟨(some 0), 889, 10, true, 344⟩, ⟨(some 3), 4816, 10, false, 862⟩, ⟨(some 8), 1163, 0, false, 1163⟩], 0x80000000000000000000000000000000000820000000100000⟩,
    0⟩,
  ⟨⟨943, 0, []⟩,
    ⟨943, rawLanesWithFallback 943 0 #v[((Nat.shiftLeft 1 14027) ||| (Nat.shiftLeft 1 26380) ||| (Nat.shiftLeft 1 31317)), 0, 0, ((Nat.shiftLeft 1 26380)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31317)), ((Nat.shiftLeft 1 14311)), ((Nat.shiftLeft 1 31317)), 0, 0, 0, ((Nat.shiftLeft 1 31297)), 0, ((Nat.shiftLeft 1 2632)), 0, ((Nat.shiftLeft 1 18936)), 0, ((Nat.shiftLeft 1 31317)), 0, 0, 0], [⟨(some 1), 15343, 11, false, 1279⟩, ⟨(some 2), 3606, 13, false, 25⟩, ⟨(some 3), 4879, 10, false, 3043⟩, ⟨(some 4), 2118, 0, false, 2118⟩, ⟨(some 5), 21115, 3, false, 2351⟩, ⟨(some 8), 1135, 0, false, 1135⟩], 0x20000800000080001000000000004010020000000000000800000002c⟩,
    0⟩,
  ⟨⟨946, 0, []⟩,
    ⟨946, rawLanesWithFallback 946 0 #v[((Nat.shiftLeft 1 1109) ||| (Nat.shiftLeft 1 32969)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1248) ||| (Nat.shiftLeft 1 2872) ||| (Nat.shiftLeft 1 39436)), ((Nat.shiftLeft 1 13621) ||| (Nat.shiftLeft 1 28968)), 0, ((Nat.shiftLeft 1 12947) ||| (Nat.shiftLeft 1 27427) ||| (Nat.shiftLeft 1 33888)), ((Nat.shiftLeft 1 38878)), 0, 0, ((Nat.shiftLeft 1 38878)), ((Nat.shiftLeft 1 4396) ||| (Nat.shiftLeft 1 4728)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1397)), 0, 0, 0], [⟨(some 0), 878, 0, false, 878⟩, ⟨(some 2), 3609, 13, false, 33⟩, ⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 4), 2121, 0, false, 2121⟩, ⟨(some 6), 26142, 14, false, 3094⟩, ⟨(some 8), 1138, 0, false, 1138⟩, ⟨(some 9), 32622, 1, true, 7729⟩], 0x200000000000000000040010000000084100008080800000000000008⟩,
    0⟩,
  ⟨⟨948, 0, []⟩,
    ⟨948, rawLanesWithFallback 948 0 #v[0, ((Nat.shiftLeft 1 1272) ||| (Nat.shiftLeft 1 35290)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30119)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3427)), 0, 0, 0, ((Nat.shiftLeft 1 1430) ||| (Nat.shiftLeft 1 26973)), 0, 0], [⟨(some 0), 873, 0, false, 873⟩, ⟨(some 2), 3619, 13, false, 38⟩, ⟨(some 3), 4884, 12, true, 757⟩, ⟨(some 6), 26149, 1, true, 6202⟩], 0x80000000004000000000000000000000080000000000000000000005000⟩,
    0⟩,
  ⟨⟨950, 0, []⟩,
    ⟨950, rawLanesWithFallback 950 0 #v[0, ((Nat.shiftLeft 1 39649)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 874, 0, false, 874⟩], 0x1000⟩,
    0⟩,
  ⟨⟨952, 0, []⟩,
    ⟨952, rawLanesWithFallback 952 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38759)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38759)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4888, 10, true, 2002⟩, ⟨(some 4), 2133, 10, false, 1431⟩], 0x1000000000000000000000000400000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_6_checked : apcqiReplayRows9_6.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_6_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_6 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
