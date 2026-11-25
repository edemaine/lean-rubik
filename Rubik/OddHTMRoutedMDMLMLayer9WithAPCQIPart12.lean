module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_12 : List RawMixedReplayRow := [
  ⟨⟨1344, 0, []⟩,
    ⟨1344, rawLanesWithFallback 1344 0 #v[0, 0, ((Nat.shiftLeft 1 26112)), 0, ((Nat.shiftLeft 1 26112)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25409)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1076, 10, true, 1027⟩, ⟨(some 1), 15744, 2, true, 318⟩], 0x800000000000000000000000000000200000800000⟩,
    0⟩,
  ⟨⟨1348, 0, []⟩,
    ⟨1348, rawLanesWithFallback 1348 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 76)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1079, 10, true, 1067⟩], 0x1000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1353, 0, []⟩,
    ⟨1353, rawLanesWithFallback 1353 0 #v[((Nat.shiftLeft 1 914) ||| (Nat.shiftLeft 1 31988)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21430)), ((Nat.shiftLeft 1 31416)), ((Nat.shiftLeft 1 14075)), 0, 0], [⟨(some 1), 15753, 11, false, 1175⟩, ⟨(some 5), 21549, 6, false, 6071⟩, ⟨(some 6), 26624, 6, false, 6781⟩, ⟨(some 8), 747, 0, false, 747⟩, ⟨(some 9), 33104, 15, true, 7659⟩], 0x2000401000000000000000000000000000000000000000000000000000204⟩,
    0⟩,
  ⟨⟨1355, 0, []⟩,
    ⟨1355, rawLanesWithFallback 1355 0 #v[((Nat.shiftLeft 1 930) ||| (Nat.shiftLeft 1 16054)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16054)), 0, ((Nat.shiftLeft 1 197)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34713)), 0, ((Nat.shiftLeft 1 38556)), ((Nat.shiftLeft 1 31733)), 0, ((Nat.shiftLeft 1 197)), ((Nat.shiftLeft 1 21210) ||| (Nat.shiftLeft 1 38556)), 0, 0], [⟨(some 0), 1071, 10, true, 995⟩, ⟨(some 1), 15755, 11, false, 1167⟩, ⟨(some 2), 3752, 9, false, 3446⟩, ⟨(some 3), 4354, 7, true, 33⟩, ⟨(some 8), 749, 0, true, 747⟩, ⟨(some 9), 33103, 12, false, 7659⟩], 0x2010080000120000000800000000000000000000100000800000000000210⟩,
    0⟩,
  ⟨⟨1358, 0, []⟩,
    ⟨1358, rawLanesWithFallback 1358 0 #v[0, 0, ((Nat.shiftLeft 1 9552)), 0, 0, 0, ((Nat.shiftLeft 1 9552)), ((Nat.shiftLeft 1 2312)), ((Nat.shiftLeft 1 2312)), 0, 0, 0, ((Nat.shiftLeft 1 9552) ||| (Nat.shiftLeft 1 15916)), 0, ((Nat.shiftLeft 1 2312)), ((Nat.shiftLeft 1 12002) ||| (Nat.shiftLeft 1 22451)), ((Nat.shiftLeft 1 26683) ||| (Nat.shiftLeft 1 36751)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 925)), ((Nat.shiftLeft 1 35449))], [⟨(some 1), 15758, 11, false, 1162⟩, ⟨(some 2), 3767, 0, false, 3767⟩, ⟨(some 4), 1961, 10, false, 905⟩, ⟨(some 6), 26633, 1, false, 12573⟩, ⟨(some 7), 6472, 11, true, 6040⟩, ⟨(some 8), 756, 0, false, 756⟩], 0x100080000000000000002041002000300000000001000108000000000001000000⟩,
    0⟩,
  ⟨⟨1359, 0, []⟩,
    ⟨1359, rawLanesWithFallback 1359 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3076)), 0, 0, 0, ((Nat.shiftLeft 1 3076)), 0, 0, 0, ((Nat.shiftLeft 1 36313)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37424)), 0, 0, 0, ((Nat.shiftLeft 1 3076) ||| (Nat.shiftLeft 1 37424)), 0, ((Nat.shiftLeft 1 3076)), 0], [⟨(some 3), 4347, 7, false, 3629⟩, ⟨(some 4), 1960, 10, false, 880⟩, ⟨(some 8), 757, 0, false, 757⟩], 0x800002100000000001000000000000040000000000400000000004000000000⟩,
    0⟩,
  ⟨⟨1363, 0, []⟩,
    ⟨1363, rawLanesWithFallback 1363 0 #v[0, 0, ((Nat.shiftLeft 1 5955)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3756, 3, false, 2275⟩], 0x2000000⟩,
    0⟩,
  ⟨⟨1374, 0, []⟩,
    ⟨1374, rawLanesWithFallback 1374 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26057)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26057)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 33058, 6, false, 16292⟩], 0x40000000000000000000000000000020000000000000000⟩,
    0⟩,
  ⟨⟨1375, 0, []⟩,
    ⟨1375, rawLanesWithFallback 1375 0 #v[0, ((Nat.shiftLeft 1 7965)), 0, 0, ((Nat.shiftLeft 1 28895)), 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 25481) ||| (Nat.shiftLeft 1 33484)), 0, 0, ((Nat.shiftLeft 1 15575)), 0, ((Nat.shiftLeft 1 29230)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40086)), 0, 0, ((Nat.shiftLeft 1 33484)), 0, 0], [⟨(some 0), 1048, 0, false, 1048⟩, ⟨(some 1), 15775, 11, false, 1039⟩, ⟨(some 3), 4383, 10, false, 1487⟩, ⟨(some 8), 727, 0, false, 727⟩, ⟨(some 9), 33059, 10, false, 19361⟩], 0x20000008000000000000000000004000080000010100001000000200000⟩,
    0⟩,
  ⟨⟨1379, 0, []⟩,
    ⟨1379, rawLanesWithFallback 1379 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3717) ||| (Nat.shiftLeft 1 29004)), 0, ((Nat.shiftLeft 1 36351)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7374) ||| (Nat.shiftLeft 1 28879))], [⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 3), 4384, 7, true, 1449⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩], 0x10000000000000000000000000000000020000300000000000000000000000000⟩,
    0⟩,
  ⟨⟨1383, 0, []⟩,
    ⟨1383, rawLanesWithFallback 1383 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1736) ||| (Nat.shiftLeft 1 2348)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3790, 10, true, 3507⟩, ⟨(some 7), 6401, 0, false, 6401⟩], 0x108000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1384, 0, []⟩,
    ⟨1384, rawLanesWithFallback 1384 0 #v[0, ((Nat.shiftLeft 1 7269) ||| (Nat.shiftLeft 1 40159)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6824) ||| (Nat.shiftLeft 1 11432)), 0, 0, ((Nat.shiftLeft 1 1068) ||| (Nat.shiftLeft 1 7269)), 0, 0, ((Nat.shiftLeft 1 33196)), 0, 0, ((Nat.shiftLeft 1 33196)), 0, 0, ((Nat.shiftLeft 1 11237)), 0, 0], [⟨(some 0), 1039, 0, false, 1039⟩, ⟨(some 3), 4379, 7, false, 1487⟩, ⟨(some 6), 26583, 3, false, 7007⟩, ⟨(some 9), 33063, 4, false, 5961⟩], 0x10000000080000000400000090000000080000000000000000000201000⟩,
    0⟩
]

private theorem apcqiReplayRows9_12_checked : apcqiReplayRows9_12.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_12_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_12 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
