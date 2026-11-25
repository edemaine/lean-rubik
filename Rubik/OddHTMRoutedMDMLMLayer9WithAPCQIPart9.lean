module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_9 : List RawMixedReplayRow := [
  ⟨⟨1122, 0, []⟩,
    ⟨1122, rawLanesWithFallback 1122 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2224)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6510)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3987, 0, true, 3509⟩], 0x2000000000000000000000000400000000000000⟩,
    0⟩,
  ⟨⟨1125, 0, []⟩,
    ⟨1125, rawLanesWithFallback 1125 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11535) ||| (Nat.shiftLeft 1 15442) ||| (Nat.shiftLeft 1 19763)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8649))], [⟨(some 2), 3989, 10, true, 3766⟩, ⟨(some 7), 6045, 0, false, 6045⟩], 0x200000000000000000000001000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1126, 0, []⟩,
    ⟨1126, rawLanesWithFallback 1126 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 812)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1301, 10, false, 177⟩], 0x100000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1138, 0, []⟩,
    ⟨1138, rawLanesWithFallback 1138 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3432)), 0, ((Nat.shiftLeft 1 34780) ||| (Nat.shiftLeft 1 38979)), (decodePositions 5 0x3957070620d32818e701b29), 0, 0, 0, 0, (decodePositions 4 0x101921c1a406b40057a), 0, 0, ((Nat.shiftLeft 1 7574)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22423)), ((Nat.shiftLeft 1 2713))], [⟨(some 1), 15538, 11, false, 878⟩, ⟨(some 2), 4041, 10, false, 1197⟩, ⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 9), 32788, 12, false, 12866⟩], 0x20200000000000000000800000240000000000000108080000800000000000000⟩,
    0⟩,
  ⟨⟨1144, 0, []⟩,
    ⟨1144, rawLanesWithFallback 1144 0 #v[((Nat.shiftLeft 1 36522)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36522)), 0, ((Nat.shiftLeft 1 36522)), 0, 0, ((Nat.shiftLeft 1 36522)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36522)), 0, 0, 0, 0], [⟨(some 2), 4053, 10, true, 2081⟩, ⟨(some 4), 1808, 10, false, 1140⟩, ⟨(some 7), 6064, 6, false, 5829⟩], 0x400000000000000080000000020001000000000000000000000008⟩,
    0⟩,
  ⟨⟨1162, 0, []⟩,
    ⟨1162, rawLanesWithFallback 1162 0 #v[0, 0, 0, ((Nat.shiftLeft 1 7758) ||| (Nat.shiftLeft 1 10077)), 0, 0, 0, ((Nat.shiftLeft 1 9502)), 0, 0, ((Nat.shiftLeft 1 10077)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10077)), 0, 0, 0], [⟨(some 2), 4073, 10, false, 2577⟩, ⟨(some 3), 4698, 5, false, 1344⟩, ⟨(some 7), 6082, 0, false, 6082⟩], 0x80000000000000000000000000040000002000000000022000000000⟩,
    0⟩,
  ⟨⟨1163, 0, []⟩,
    ⟨1163, rawLanesWithFallback 1163 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1416) ||| (Nat.shiftLeft 1 19863)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1430)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1263, 0, false, 1263⟩, ⟨(some 6), 26357, 8, false, 1917⟩, ⟨(some 9), 32837, 7, true, 6082⟩], 0x20000000000000000000000410000000000000000000000000⟩,
    0⟩,
  ⟨⟨1167, 0, []⟩,
    ⟨1167, rawLanesWithFallback 1167 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1097) ||| (Nat.shiftLeft 1 26525) ||| (Nat.shiftLeft 1 37863)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1097)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1259, 0, false, 1259⟩, ⟨(some 3), 4694, 15, true, 754⟩], 0x2000000000000000000001000000000000⟩,
    0⟩,
  ⟨⟨1173, 0, []⟩,
    ⟨1173, rawLanesWithFallback 1173 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17564)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1864, 10, false, 1817⟩], 0x200000000000000000000000⟩,
    0⟩,
  ⟨⟨1175, 0, []⟩,
    ⟨1175, rawLanesWithFallback 1175 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 915)), 0, 0, 0, 0, 0, 0], [⟨(some 8), 927, 0, false, 927⟩], 0x10000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1182, 0, []⟩,
    ⟨1182, rawLanesWithFallback 1182 0 #v[0, (decodePositions 4 0xd79e068c402018037d), ((Nat.shiftLeft 1 7431) ||| (Nat.shiftLeft 1 10158) ||| (Nat.shiftLeft 1 36532)), 0, 0, 0, (decodePositions 5 0x8a190f62a12a201ba483714), 0, 0, ((Nat.shiftLeft 1 7431)), 0, 0, (decodePositions 4 0x1232e12a200dd081764), ((Nat.shiftLeft 1 81) ||| (Nat.shiftLeft 1 5132)), 0, ((Nat.shiftLeft 1 7073)), 0, ((Nat.shiftLeft 1 35319)), 0, 0, 0, ((Nat.shiftLeft 1 3893) ||| (Nat.shiftLeft 1 13653) ||| (Nat.shiftLeft 1 36729)), ((Nat.shiftLeft 1 14837)), ((Nat.shiftLeft 1 8873) ||| (Nat.shiftLeft 1 27954))], [⟨(some 0), 1241, 0, false, 1241⟩, ⟨(some 2), 3975, 10, false, 2638⟩, ⟨(some 4), 1886, 0, false, 1886⟩, ⟨(some 5), 20976, 3, false, 3378⟩, ⟨(some 6), 26376, 4, true, 1495⟩, ⟨(some 7), 6102, 14, false, 1303⟩, ⟨(some 9), 32856, 6, false, 5490⟩], 0x280400a0000000002000008000000450a0000001000000010800000000080e1000⟩,
    0⟩,
  ⟨⟨1193, 0, []⟩,
    ⟨1193, rawLanesWithFallback 1193 0 #v[0, ((Nat.shiftLeft 1 3956) ||| (Nat.shiftLeft 1 16007)), ((Nat.shiftLeft 1 3821) ||| (Nat.shiftLeft 1 16396)), 0, 0, ((Nat.shiftLeft 1 1549)), 0, 0, ((Nat.shiftLeft 1 28429)), 0, 0, ((Nat.shiftLeft 1 4244) ||| (Nat.shiftLeft 1 39220)), 0, 0, 0, ((Nat.shiftLeft 1 11413)), 0, 0, ((Nat.shiftLeft 1 2389) ||| (Nat.shiftLeft 1 6489)), 0, 0, ((Nat.shiftLeft 1 888)), 0, 0], [⟨(some 0), 1230, 0, false, 1230⟩, ⟨(some 1), 15593, 11, false, 1241⟩, ⟨(some 2), 3978, 0, false, 3978⟩, ⟨(some 3), 4737, 0, true, 3767⟩, ⟨(some 4), 1882, 10, false, 1120⟩, ⟨(some 6), 26392, 15, false, 6040⟩, ⟨(some 7), 6113, 0, false, 6113⟩, ⟨(some 8), 853, 0, false, 853⟩], 0x1000000000400000020000000000220000000040000001000000020804000⟩,
    0⟩
]

private theorem apcqiReplayRows9_9_checked : apcqiReplayRows9_9.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_9_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_9 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
