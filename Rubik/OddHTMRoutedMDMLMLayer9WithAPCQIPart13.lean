module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_13 : List RawMixedReplayRow := [
  ⟨⟨1385, 0, []⟩,
    ⟨1385, rawLanesWithFallback 1385 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 856)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 856)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 33062, 4, false, 6442⟩], 0x200000000000000008000000000000000000000⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[((Nat.shiftLeft 1 4322)), ((Nat.shiftLeft 1 10934) ||| (Nat.shiftLeft 1 23789)), ((Nat.shiftLeft 1 6929) ||| (Nat.shiftLeft 1 29013)), ((Nat.shiftLeft 1 2184) ||| (Nat.shiftLeft 1 4322)), (decodePositions 4 0xb9da0d6f417368274e), (decodePositions 12 0x131201d6d035e286aa50d01c1571822ee0418f082420e4e40d7d80322), 0, 0, 0, ((Nat.shiftLeft 1 16085) ||| (Nat.shiftLeft 1 23789)), ((Nat.shiftLeft 1 2184) ||| (Nat.shiftLeft 1 4322)), ((Nat.shiftLeft 1 37688)), 0, 0, 0, ((Nat.shiftLeft 1 5803)), ((Nat.shiftLeft 1 4322)), ((Nat.shiftLeft 1 10934)), ((Nat.shiftLeft 1 6929) ||| (Nat.shiftLeft 1 29013)), 0, 0, ((Nat.shiftLeft 1 15130)), (decodePositions 13 0x85e80f9f61d6d0374e06bc50d54a1a8b83407045dc0831e0e4e4152881bc3), 0], [⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 1), 15786, 5, false, 1034⟩, ⟨(some 2), 3781, 0, true, 2587⟩, ⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 4), 1978, 0, false, 1978⟩, ⟨(some 6), 26568, 4, false, 2252⟩, ⟨(some 8), 738, 0, false, 738⟩, ⟨(some 9), 33048, 10, false, 17882⟩], 0x1a390000000100200010004000000000040c2010000000030b40605100200010⟩,
    0⟩,
  ⟨⟨1398, 0, []⟩,
    ⟨1398, rawLanesWithFallback 1398 0 #v[((Nat.shiftLeft 1 19253)), 0, (decodePositions 4 0xfbd81a4141b1b00082), 0, ((Nat.shiftLeft 1 13878) ||| (Nat.shiftLeft 1 32236)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19253) ||| (Nat.shiftLeft 1 32122)), ((Nat.shiftLeft 1 26885)), 0, ((Nat.shiftLeft 1 13878))], [⟨(some 2), 3823, 10, true, 3043⟩, ⟨(some 4), 1999, 0, false, 1999⟩, ⟨(some 5), 21570, 3, false, 2614⟩, ⟨(some 7), 6436, 8, true, 2126⟩], 0x80000101000000000000000000000000000000000000000000002000018000008⟩,
    0⟩,
  ⟨⟨1400, 0, []⟩,
    ⟨1400, rawLanesWithFallback 1400 0 #v[((Nat.shiftLeft 1 12170)), 0, 0, 0, ((Nat.shiftLeft 1 19717)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1923)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32169)), 0, 0, 0, 0, 0], [⟨(some 0), 1021, 10, true, 1004⟩, ⟨(some 1), 15800, 11, false, 1414⟩, ⟨(some 3), 4328, 13, false, 61⟩, ⟨(some 8), 804, 0, true, 756⟩], 0x80000000000000200000000000000000000000400000000010⟩,
    0⟩,
  ⟨⟨1405, 0, []⟩,
    ⟨1405, rawLanesWithFallback 1405 0 #v[0, ((Nat.shiftLeft 1 963)), 0, 0, ((Nat.shiftLeft 1 30244)), 0, ((Nat.shiftLeft 1 5285) ||| (Nat.shiftLeft 1 25506)), 0, 0, 0, 0, ((Nat.shiftLeft 1 965)), 0, 0, 0, ((Nat.shiftLeft 1 28997)), 0, 0, ((Nat.shiftLeft 1 20546)), 0, 0, ((Nat.shiftLeft 1 916)), 0, 0], [⟨(some 0), 1016, 0, false, 1016⟩, ⟨(some 1), 15805, 12, false, 321⟩, ⟨(some 8), 801, 0, true, 791⟩, ⟨(some 9), 33084, 12, false, 2816⟩], 0x2000000000100000000800000000004000000000008100000400000001000⟩,
    0⟩,
  ⟨⟨1406, 0, []⟩,
    ⟨1406, rawLanesWithFallback 1406 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29329)), 0], [⟨(some 3), 4334, 13, true, 61⟩], 0x40000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1411, 0, []⟩,
    ⟨1411, rawLanesWithFallback 1411 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36139)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 186) ||| (Nat.shiftLeft 1 36139)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3828, 3, true, 1945⟩, ⟨(some 3), 4339, 13, false, 62⟩], 0x800000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1414, 0, []⟩,
    ⟨1414, rawLanesWithFallback 1414 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5243)), ((Nat.shiftLeft 1 30364)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1013, 0, false, 1013⟩, ⟨(some 6), 26596, 4, false, 2840⟩], 0x8000400000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1422, 0, []⟩,
    ⟨1422, rawLanesWithFallback 1422 0 #v[((Nat.shiftLeft 1 3656)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3656)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3656) ||| (Nat.shiftLeft 1 34612)), 0, ((Nat.shiftLeft 1 3656) ||| (Nat.shiftLeft 1 34612)), 0, 0, ((Nat.shiftLeft 1 34612)), 0, 0, 0, 0], [⟨(some 2), 3799, 0, true, 2143⟩, ⟨(some 3), 4423, 13, false, 1495⟩, ⟨(some 6), 26554, 14, false, 2361⟩], 0x100000001000002000000000000000800000000000000000000010⟩,
    0⟩,
  ⟨⟨1427, 0, []⟩,
    ⟨1427, rawLanesWithFallback 1427 0 #v[((Nat.shiftLeft 1 1317) ||| (Nat.shiftLeft 1 2759) ||| (Nat.shiftLeft 1 6797)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17142) ||| (Nat.shiftLeft 1 32244) ||| (Nat.shiftLeft 1 34705)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4804)), ((Nat.shiftLeft 1 2759)), ((Nat.shiftLeft 1 39030)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 999, 0, false, 999⟩, ⟨(some 1), 15827, 11, false, 927⟩, ⟨(some 2), 3800, 6, false, 1838⟩, ⟨(some 4), 1931, 0, false, 1931⟩], 0x20200040000000000000003000000000000000000000000c⟩,
    0⟩,
  ⟨⟨1429, 0, []⟩,
    ⟨1429, rawLanesWithFallback 1429 0 #v[0, ((Nat.shiftLeft 1 35910)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3761)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3761))], [⟨(some 0), 992, 9, true, 896⟩, ⟨(some 8), 833, 0, true, 789⟩], 0x400000000000000000000040000000000000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨1431, 0, []⟩,
    ⟨1431, rawLanesWithFallback 1431 0 #v[0, 0, 0, ((Nat.shiftLeft 1 940)), ((Nat.shiftLeft 1 1204)), 0, ((Nat.shiftLeft 1 13689)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13689)), 0, 0, (decodePositions 5 0x9a541242c214243f0305782), 0, ((Nat.shiftLeft 1 13689) ||| (Nat.shiftLeft 1 34710)), ((Nat.shiftLeft 1 17967) ||| (Nat.shiftLeft 1 39508)), 0, 0, ((Nat.shiftLeft 1 912)), 0, ((Nat.shiftLeft 1 34057) ||| (Nat.shiftLeft 1 39508))], [⟨(some 0), 995, 0, false, 995⟩, ⟨(some 1), 15831, 11, false, 923⟩, ⟨(some 8), 830, 0, true, 824⟩], 0xc000010000000180300000c00000002000000000000000080000240000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_13_checked : apcqiReplayRows9_13.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_13_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_13 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
