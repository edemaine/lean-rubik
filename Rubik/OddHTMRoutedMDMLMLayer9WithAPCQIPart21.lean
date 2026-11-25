module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_21 : List RawMixedReplayRow := [
  ⟨⟨2593, 0, []⟩,
    ⟨2593, rawLanesWithFallback 2593 0 #v[0, 0, ((Nat.shiftLeft 1 4270) ||| (Nat.shiftLeft 1 34492)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5464)), 0, 0, 0, ((Nat.shiftLeft 1 38757)), 0, 0], [⟨(some 0), 4869, 10, true, 1857⟩, ⟨(some 1), 17719, 12, false, 7652⟩, ⟨(some 7), 5359, 0, false, 5359⟩, ⟨(some 9), 31399, 3, false, 7772⟩], 0x20000000008000000000000000000000000000000000000000100800000⟩,
    0⟩,
  ⟨⟨2595, 0, []⟩,
    ⟨2595, rawLanesWithFallback 2595 0 #v[0, 0, 0, ((Nat.shiftLeft 1 5750)), 0, ((Nat.shiftLeft 1 5750) ||| (Nat.shiftLeft 1 28788)), ((Nat.shiftLeft 1 6760)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 2522, 6, false, 318⟩, ⟨(some 4), 2572, 5, true, 2070⟩, ⟨(some 8), 2371, 3, false, 1363⟩], 0x8001800004000000000⟩,
    0⟩,
  ⟨⟨2604, 0, []⟩,
    ⟨2604, rawLanesWithFallback 2604 0 #v[0, ((Nat.shiftLeft 1 29774) ||| (Nat.shiftLeft 1 35848)), ((Nat.shiftLeft 1 2602) ||| (Nat.shiftLeft 1 3202)), ((Nat.shiftLeft 1 26251)), (decodePositions 4 0xdc18163980ff801134), 0, ((Nat.shiftLeft 1 9516) ||| (Nat.shiftLeft 1 13736) ||| (Nat.shiftLeft 1 40161)), 0, 0, 0, (decodePositions 5 0x955c109d818d801ef802ba4), ((Nat.shiftLeft 1 502) ||| (Nat.shiftLeft 1 3018)), (decodePositions 4 0x139c226c203a27045e5), ((Nat.shiftLeft 1 25440)), ((Nat.shiftLeft 1 25440)), ((Nat.shiftLeft 1 2602)), 0, 0, (decodePositions 4 0xe95816398054500a2a), (decodePositions 5 0x883f0c6c0164142c6e01669), 0, 0, ((Nat.shiftLeft 1 3033) ||| (Nat.shiftLeft 1 22003) ||| (Nat.shiftLeft 1 34028)), ((Nat.shiftLeft 1 40161))], [⟨(some 0), 4857, 10, false, 3767⟩, ⟨(some 1), 17726, 6, false, 2361⟩, ⟨(some 2), 2624, 10, false, 1111⟩, ⟨(some 3), 2536, 10, false, 1828⟩, ⟨(some 4), 2587, 0, false, 2587⟩, ⟨(some 5), 23484, 6, false, 2587⟩, ⟨(some 6), 25644, 9, false, 1828⟩, ⟨(some 7), 5366, 9, false, 1111⟩, ⟨(some 8), 2361, 0, false, 2361⟩, ⟨(some 9), 31406, 9, false, 3767⟩], 0x1090000000d10468000000100200400c220ca8000000000200014802002012000⟩,
    0⟩,
  ⟨⟨2614, 0, []⟩,
    ⟨2614, rawLanesWithFallback 2614 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17368)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4455)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4853, 10, false, 215⟩, ⟨(some 1), 17730, 0, false, 17730⟩], 0x800000000000000040000000000000000000000⟩,
    0⟩,
  ⟨⟨2638, 0, []⟩,
    ⟨2638, rawLanesWithFallback 2638 0 #v[0, 0, (decodePositions 6 0x423e06c6e067760b1cc099200c5f), (decodePositions 4 0xf47a038b8038500430), 0, 0, 0, ((Nat.shiftLeft 1 16236)), ((Nat.shiftLeft 1 16420)), 0, ((Nat.shiftLeft 1 1802) ||| (Nat.shiftLeft 1 32733)), ((Nat.shiftLeft 1 11061)), ((Nat.shiftLeft 1 31179) ||| (Nat.shiftLeft 1 33916) ||| (Nat.shiftLeft 1 36160)), 0, ((Nat.shiftLeft 1 10659) ||| (Nat.shiftLeft 1 16173)), 0, 0, 0, (decodePositions 4 0x130880bd0c1639803fc), ((Nat.shiftLeft 1 2993)), 0, 0, 0, ((Nat.shiftLeft 1 7598) ||| (Nat.shiftLeft 1 36160))], [⟨(some 0), 4829, 0, true, 3507⟩, ⟨(some 1), 17754, 5, true, 3507⟩, ⟨(some 2), 2527, 10, false, 1182⟩, ⟨(some 3), 2582, 10, false, 1886⟩, ⟨(some 4), 2615, 10, true, 2361⟩, ⟨(some 5), 23518, 14, true, 2361⟩, ⟨(some 8), 2314, 0, true, 2158⟩, ⟨(some 9), 31434, 2, true, 9066⟩], 0xc00000000040180800000000810000180118000020040000000000c0104800000⟩,
    0⟩,
  ⟨⟨2647, 0, []⟩,
    ⟨2647, rawLanesWithFallback 2647 0 #v[((Nat.shiftLeft 1 32974)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2863, 10, true, 2743⟩], 0x8⟩,
    0⟩,
  ⟨⟨2663, 0, []⟩,
    ⟨2663, rawLanesWithFallback 2663 0 #v[((Nat.shiftLeft 1 26833)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2761)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17852)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2270, 10, false, 1495⟩, ⟨(some 9), 31460, 1, true, 1292⟩], 0x800000000000000001000000000000020⟩,
    0⟩,
  ⟨⟨2718, 0, []⟩,
    ⟨2718, rawLanesWithFallback 2718 0 #v[((Nat.shiftLeft 1 2776)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 2382, 0, false, 2382⟩], 0x10⟩,
    0⟩,
  ⟨⟨2721, 0, []⟩,
    ⟨2721, rawLanesWithFallback 2721 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25507)), 0, ((Nat.shiftLeft 1 11463)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2046) ||| (Nat.shiftLeft 1 22799)), 0, 0], [⟨(some 0), 4740, 10, false, 1820⟩, ⟨(some 1), 17791, 5, false, 7397⟩, ⟨(some 8), 2724, 12, false, 2275⟩], 0x30000000000000000000000000008001000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2747, 0, []⟩,
    ⟨2747, rawLanesWithFallback 2747 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3363)), 0, 0, ((Nat.shiftLeft 1 35559)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2243, 0, false, 2243⟩], 0x200000001000000000000000⟩,
    0⟩,
  ⟨⟨2760, 0, []⟩,
    ⟨2760, rawLanesWithFallback 2760 0 #v[0, 0, ((Nat.shiftLeft 1 4418)), 0, 0, ((Nat.shiftLeft 1 2505)), 0, 0, ((Nat.shiftLeft 1 947) ||| (Nat.shiftLeft 1 10245)), 0, (decodePositions 4 0x108b216884260301189), ((Nat.shiftLeft 1 4418)), 0, (decodePositions 4 0x30cc05d9404e4803b3), ((Nat.shiftLeft 1 1599)), ((Nat.shiftLeft 1 4418)), 0, ((Nat.shiftLeft 1 4418)), ((Nat.shiftLeft 1 13920)), ((Nat.shiftLeft 1 11181)), 0, ((Nat.shiftLeft 1 4418)), ((Nat.shiftLeft 1 2873) ||| (Nat.shiftLeft 1 6246) ||| (Nat.shiftLeft 1 36122)), 0], [⟨none, 2760, 0, false, 2760⟩, ⟨(some 0), 4580, 10, true, 1386⟩, ⟨(some 1), 17898, 12, true, 1386⟩, ⟨(some 8), 2466, 0, true, 1386⟩, ⟨(some 9), 31578, 1, true, 1386⟩], 0x809000008000090000040080003000401800000040000000100000000400000⟩,
    0⟩,
  ⟨⟨2816, 0, []⟩,
    ⟨2816, rawLanesWithFallback 2816 0 #v[((Nat.shiftLeft 1 39629)), (decodePositions 5 0x4f8f01ffa03a400625000e0), ((Nat.shiftLeft 1 1474) ||| (Nat.shiftLeft 1 2337)), (decodePositions 4 0x11462224b03f9583022), ((Nat.shiftLeft 1 28624)), 0, 0, ((Nat.shiftLeft 1 32555)), 0, 0, ((Nat.shiftLeft 1 31090) ||| (Nat.shiftLeft 1 34527)), ((Nat.shiftLeft 1 12424)), 0, ((Nat.shiftLeft 1 35377)), 0, 0, 0, ((Nat.shiftLeft 1 4093) ||| (Nat.shiftLeft 1 11203)), (decodePositions 4 0x1d860170801500019d), ((Nat.shiftLeft 1 8739) ||| (Nat.shiftLeft 1 10130) ||| (Nat.shiftLeft 1 35377)), 0, (decodePositions 5 0x235d0189402d800298000e0), 0, 0], [⟨(some 0), 4645, 12, false, 1405⟩, ⟨(some 1), 17937, 14, false, 7389⟩, ⟨(some 2), 2339, 10, false, 1241⟩, ⟨(some 4), 2709, 10, true, 2577⟩, ⟨(some 5), 23696, 4, true, 6082⟩, ⟨(some 7), 5666, 11, false, 5490⟩, ⟨(some 8), 2409, 1, false, 1343⟩, ⟨(some 9), 31617, 9, false, 19367⟩], 0x20100020d92300000000000800000408000000080000000020c100a300400⟩,
    0⟩
]

private theorem apcqiReplayRows9_21_checked : apcqiReplayRows9_21.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_21_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_21 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_21_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
