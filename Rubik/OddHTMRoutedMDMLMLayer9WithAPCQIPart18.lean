module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_18 : List RawMixedReplayRow := [
  ⟨⟨2052, 0, []⟩,
    ⟨2052, rawLanesWithFallback 2052 0 #v[0, 0, 0, ((Nat.shiftLeft 1 25464)), 0, ((Nat.shiftLeft 1 3024) ||| (Nat.shiftLeft 1 13516) ||| (Nat.shiftLeft 1 35524)), 0, 0, ((Nat.shiftLeft 1 3024) ||| (Nat.shiftLeft 1 13516) ||| (Nat.shiftLeft 1 35524)), ((Nat.shiftLeft 1 4873) ||| (Nat.shiftLeft 1 22703) ||| (Nat.shiftLeft 1 35493)), 0, ((Nat.shiftLeft 1 3443)), ((Nat.shiftLeft 1 20036)), ((Nat.shiftLeft 1 26364)), ((Nat.shiftLeft 1 25464)), 0, 0, 0, ((Nat.shiftLeft 1 18536)), 0, 0, ((Nat.shiftLeft 1 3837)), ((Nat.shiftLeft 1 26364)), ((Nat.shiftLeft 1 30457))], [⟨(some 0), 1689, 10, true, 1384⟩, ⟨(some 1), 17268, 12, true, 1384⟩, ⟨(some 8), 3352, 0, true, 1384⟩, ⟨(some 9), 32293, 3, true, 1384⟩], 0x400009000000000100000000100001200004003004040000020200080000000000⟩,
    0⟩,
  ⟨⟨2067, 0, []⟩,
    ⟨2067, rawLanesWithFallback 2067 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26617)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26617)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26617)), 0, 0, 0], [⟨(some 2), 868, 0, false, 868⟩, ⟨(some 4), 4845, 10, false, 2373⟩], 0x80000000000000008000000000000000000000001000000000000000⟩,
    0⟩,
  ⟨⟨2068, 0, []⟩,
    ⟨2068, rawLanesWithFallback 2068 0 #v[0, ((Nat.shiftLeft 1 3080)), 0, 0, ((Nat.shiftLeft 1 3080)), ((Nat.shiftLeft 1 7589)), ((Nat.shiftLeft 1 3080)), 0, ((Nat.shiftLeft 1 7589)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7589)), 0], [⟨(some 2), 867, 0, false, 867⟩, ⟨(some 3), 3640, 7, false, 2248⟩, ⟨(some 6), 27244, 4, false, 2248⟩], 0x20000000000000000000000000000000000000800002000401000000008000⟩,
    0⟩,
  ⟨⟨2070, 0, []⟩,
    ⟨2070, rawLanesWithFallback 2070 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32665)), 0, 0, ((Nat.shiftLeft 1 32665) ||| (Nat.shiftLeft 1 32997)), 0, 0, ((Nat.shiftLeft 1 31779) ||| (Nat.shiftLeft 1 32665)), 0, 0, 0, 0, 0], [⟨(some 0), 1793, 10, true, 1427⟩, ⟨(some 1), 17194, 5, true, 2577⟩, ⟨(some 3), 3632, 7, false, 2275⟩, ⟨(some 6), 27246, 14, false, 2356⟩], 0x500000010400000002000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2073, 0, []⟩,
    ⟨2073, rawLanesWithFallback 2073 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22645)), 0, ((Nat.shiftLeft 1 22645)), 0, 0, 0, ((Nat.shiftLeft 1 22645)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36280)), 0, 0, 0, 0], [⟨(some 2), 874, 0, false, 874⟩, ⟨(some 3), 3631, 7, false, 2996⟩], 0x200000000000002000000000020000100000000000000000000000⟩,
    0⟩,
  ⟨⟨2076, 0, []⟩,
    ⟨2076, rawLanesWithFallback 2076 0 #v[0, 0, 0, (decodePositions 4 0x7118087c80ffa80d69), 0, ((Nat.shiftLeft 1 8813) ||| (Nat.shiftLeft 1 13512)), 0, 0, (decodePositions 6 0x480008a0a0dc860e6400ecc81cd2), 0, (decodePositions 4 0x11b60092c40ecc80ec4), 0, 0, (decodePositions 4 0x95260ead4189681135), (decodePositions 6 0x4b0208a250d7241a3802549822cb), ((Nat.shiftLeft 1 21831)), 0, 0, ((Nat.shiftLeft 1 12654) ||| (Nat.shiftLeft 1 22511)), 0, 0, 0, ((Nat.shiftLeft 1 32208)), 0], [⟨(some 0), 1785, 10, true, 1379⟩, ⟨(some 1), 17197, 12, true, 1379⟩, ⟨(some 2), 883, 0, false, 883⟩, ⟨(some 4), 4837, 10, false, 883⟩, ⟨(some 5), 22260, 2, true, 5854⟩, ⟨(some 7), 7094, 8, true, 5854⟩, ⟨(some 8), 3279, 0, true, 1379⟩, ⟨(some 9), 32389, 3, true, 1379⟩], 0x400000000008800000020082980000000908006020000001200001800000000⟩,
    0⟩,
  ⟨⟨2081, 0, []⟩,
    ⟨2081, rawLanesWithFallback 2081 0 #v[0, ((Nat.shiftLeft 1 3056)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3629, 0, false, 3629⟩], 0x8000⟩,
    0⟩,
  ⟨⟨2096, 0, []⟩,
    ⟨2096, rawLanesWithFallback 2096 0 #v[((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 7227)), 0, ((Nat.shiftLeft 1 3153) ||| (Nat.shiftLeft 1 3433) ||| (Nat.shiftLeft 1 26477)), 0, 0, ((Nat.shiftLeft 1 3411)), 0, 0, 0, ((Nat.shiftLeft 1 3433)), ((Nat.shiftLeft 1 3411)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 7227)), 0, ((Nat.shiftLeft 1 3153) ||| (Nat.shiftLeft 1 3433)), 0, ((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 7227)), 0, 0, 0], [⟨(some 0), 1765, 10, true, 1411⟩, ⟨(some 2), 899, 0, false, 899⟩, ⟨(some 3), 3660, 6, false, 756⟩], 0x180000080000800000000000000020010000000000400000002800010⟩,
    0⟩,
  ⟨⟨2103, 0, []⟩,
    ⟨2103, rawLanesWithFallback 2103 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8500) ||| (Nat.shiftLeft 1 25402)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 3254, 6, true, 182⟩], 0x400000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2118, 0, []⟩,
    ⟨2118, rawLanesWithFallback 2118 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2292)), ((Nat.shiftLeft 1 8764)), 0, 0, 0, ((Nat.shiftLeft 1 33443)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3730)), 0, 0, ((Nat.shiftLeft 1 3153)), 0, 0, 0, ((Nat.shiftLeft 1 7943) ||| (Nat.shiftLeft 1 21419))], [⟨(some 1), 17239, 3, false, 5385⟩, ⟨(some 2), 943, 0, false, 943⟩, ⟨(some 8), 3327, 0, true, 1355⟩, ⟨(some 9), 32362, 3, true, 6416⟩], 0x800000000000100000020000000000000000002000000000000240000000000000⟩,
    0⟩,
  ⟨⟨2121, 0, []⟩,
    ⟨2121, rawLanesWithFallback 2121 0 #v[(decodePositions 4 0x1117a217183c2980965), ((Nat.shiftLeft 1 2336) ||| (Nat.shiftLeft 1 24052)), ((Nat.shiftLeft 1 4681) ||| (Nat.shiftLeft 1 35113)), 0, (decodePositions 4 0x10714204f0377485af3), ((Nat.shiftLeft 1 3449)), ((Nat.shiftLeft 1 2336) ||| (Nat.shiftLeft 1 34265)), ((Nat.shiftLeft 1 13001) ||| (Nat.shiftLeft 1 13517)), ((Nat.shiftLeft 1 26224)), ((Nat.shiftLeft 1 11581)), 0, ((Nat.shiftLeft 1 35113)), (decodePositions 5 0x8b1511252204f01bd902d3d), 0, 0, ((Nat.shiftLeft 1 33084)), 0, ((Nat.shiftLeft 1 28868)), 0, ((Nat.shiftLeft 1 32541)), ((Nat.shiftLeft 1 13381) ||| (Nat.shiftLeft 1 18190) ||| (Nat.shiftLeft 1 34922)), ((Nat.shiftLeft 1 33084)), ((Nat.shiftLeft 1 2536) ||| (Nat.shiftLeft 1 7384) ||| (Nat.shiftLeft 1 26933)), ((Nat.shiftLeft 1 11581) ||| (Nat.shiftLeft 1 11621))], [⟨(some 0), 1740, 6, false, 848⟩, ⟨(some 2), 946, 0, false, 946⟩, ⟨(some 3), 3609, 13, false, 33⟩, ⟨(some 4), 4882, 10, false, 3094⟩, ⟨(some 5), 22287, 10, false, 7911⟩, ⟨(some 6), 27319, 4, false, 7397⟩, ⟨(some 7), 7153, 3, false, 471⟩, ⟨(some 8), 3329, 0, true, 1245⟩, ⟨(some 9), 32360, 12, false, 7136⟩], 0x502210008280000020000010000001280100001002008410004120000420a0412⟩,
    0⟩,
  ⟨⟨2126, 0, []⟩,
    ⟨2126, rawLanesWithFallback 2126 0 #v[0, ((Nat.shiftLeft 1 6893)), 0, 0, ((Nat.shiftLeft 1 3796)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6179)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4895, 10, false, 2351⟩], 0x8000000000000000000000000002000000010000⟩,
    0⟩
]

private theorem apcqiReplayRows9_18_checked : apcqiReplayRows9_18.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_18_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_18 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
