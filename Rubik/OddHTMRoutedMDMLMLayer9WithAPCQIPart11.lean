module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_11 : List RawMixedReplayRow := [
  ⟨⟨1268, 0, []⟩,
    ⟨1268, rawLanesWithFallback 1268 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1432)), 0, 0, ((Nat.shiftLeft 1 2392) ||| (Nat.shiftLeft 1 7090) ||| (Nat.shiftLeft 1 17890)), 0, 0, ((Nat.shiftLeft 1 17183)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2392)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2392)), 0], [⟨(some 2), 4257, 0, true, 3407⟩, ⟨(some 3), 4498, 14, true, 983⟩], 0x40000000000000000800000000000010000000180000000400000000000000⟩,
    0⟩,
  ⟨⟨1279, 0, []⟩,
    ⟨1279, rawLanesWithFallback 1279 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1363)), 0, ((Nat.shiftLeft 1 29452)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34518)), 0, 0, ((Nat.shiftLeft 1 29452)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1144, 0, false, 1144⟩, ⟨(some 4), 1446, 7, false, 108⟩, ⟨(some 5), 21397, 12, true, 2721⟩], 0x2000000001000000000000000000002000000400000000⟩,
    0⟩,
  ⟨⟨1282, 0, []⟩,
    ⟨1282, rawLanesWithFallback 1282 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34475)), 0], [⟨(some 7), 6293, 8, false, 2073⟩], 0x400000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1291, 0, []⟩,
    ⟨1291, rawLanesWithFallback 1291 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1076) ||| (Nat.shiftLeft 1 1316) ||| (Nat.shiftLeft 1 30456)), (decodePositions 4 0x104462082c153c81903), ((Nat.shiftLeft 1 1779)), ((Nat.shiftLeft 1 2879)), ((Nat.shiftLeft 1 51) ||| (Nat.shiftLeft 1 683) ||| (Nat.shiftLeft 1 4851)), ((Nat.shiftLeft 1 16481)), (decodePositions 4 0x11e4c2088c410582a79), ((Nat.shiftLeft 1 15413) ||| (Nat.shiftLeft 1 15631)), ((Nat.shiftLeft 1 28575)), (decodePositions 7 0x23c9841118820b0d154123381a1502a79), ((Nat.shiftLeft 1 1779) ||| (Nat.shiftLeft 1 16389)), 0, ((Nat.shiftLeft 1 14554) ||| (Nat.shiftLeft 1 20093)), 0, 0, ((Nat.shiftLeft 1 12144)), ((Nat.shiftLeft 1 1316)), ((Nat.shiftLeft 1 6815)), ((Nat.shiftLeft 1 3667)), 0, (decodePositions 5 0x82231041612338202b82a79)], [⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 2), 4284, 0, true, 2076⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 4), 1452, 0, false, 1452⟩, ⟨(some 5), 21404, 6, false, 9535⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 7), 6310, 0, false, 6310⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0x1a00000420000420000000020000410a8101800e000400c4000803040400000000⟩,
    0⟩,
  ⟨⟨1292, 0, []⟩,
    ⟨1292, rawLanesWithFallback 1292 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2771)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1128, 4, false, 46⟩], 0x100000000000000⟩,
    0⟩,
  ⟨⟨1303, 0, []⟩,
    ⟨1303, rawLanesWithFallback 1303 0 #v[((Nat.shiftLeft 1 1172) ||| (Nat.shiftLeft 1 31185)), 0, ((Nat.shiftLeft 1 20387) ||| (Nat.shiftLeft 1 24261)), 0, ((Nat.shiftLeft 1 30820)), 0, 0, 0, ((Nat.shiftLeft 1 21071) ||| (Nat.shiftLeft 1 24698)), ((Nat.shiftLeft 1 34432)), 0, ((Nat.shiftLeft 1 35252)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1172)), 0, ((Nat.shiftLeft 1 20387) ||| (Nat.shiftLeft 1 30825)), ((Nat.shiftLeft 1 29226)), 0, 0, ((Nat.shiftLeft 1 4286) ||| (Nat.shiftLeft 1 38898)), ((Nat.shiftLeft 1 1401) ||| (Nat.shiftLeft 1 9849) ||| (Nat.shiftLeft 1 20387))], [⟨(some 0), 1120, 0, false, 1120⟩, ⟨(some 1), 15703, 11, false, 1303⟩, ⟨(some 3), 4446, 10, false, 3378⟩, ⟨(some 4), 1519, 13, true, 1495⟩, ⟨(some 6), 26505, 4, false, 7907⟩, ⟨(some 8), 1286, 9, false, 878⟩, ⟨(some 9), 32985, 15, false, 6401⟩], 0x504008000008000480020000000000000040000082020000000001000005000200⟩,
    0⟩,
  ⟨⟨1304, 0, []⟩,
    ⟨1304, rawLanesWithFallback 1304 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 2696) ||| (Nat.shiftLeft 1 16417)), 0, ((Nat.shiftLeft 1 16417)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2696) ||| (Nat.shiftLeft 1 2818) ||| (Nat.shiftLeft 1 32943)), 0, 0, ((Nat.shiftLeft 1 2818)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32579)), 0, 0, 0, 0], [⟨(some 2), 4208, 10, true, 2070⟩, ⟨(some 3), 4451, 10, true, 2026⟩, ⟨(some 7), 6336, 8, false, 344⟩], 0x2000000000000000004000000400000000000000400022000000000⟩,
    0⟩,
  ⟨⟨1309, 0, []⟩,
    ⟨1309, rawLanesWithFallback 1309 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1369) ||| (Nat.shiftLeft 1 10142)), 0, 0], [⟨(some 1), 15709, 2, false, 177⟩, ⟨(some 8), 1292, 0, false, 1292⟩], 0x1020000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1312, 0, []⟩,
    ⟨1312, rawLanesWithFallback 1312 0 #v[((Nat.shiftLeft 1 438) ||| (Nat.shiftLeft 1 8887)), 0, ((Nat.shiftLeft 1 5478)), 0, ((Nat.shiftLeft 1 7186)), ((Nat.shiftLeft 1 1032)), 0, 0, (decodePositions 4 0x456e06df00d47002b5), ((Nat.shiftLeft 1 40184)), ((Nat.shiftLeft 1 3647) ||| (Nat.shiftLeft 1 8887)), ((Nat.shiftLeft 1 7358) ||| (Nat.shiftLeft 1 24510)), 0, ((Nat.shiftLeft 1 7036)), ((Nat.shiftLeft 1 6798) ||| (Nat.shiftLeft 1 8887)), (decodePositions 5 0x79d007ab60bd4c171981816), ((Nat.shiftLeft 1 3647)), ((Nat.shiftLeft 1 24510)), ((Nat.shiftLeft 1 12110) ||| (Nat.shiftLeft 1 19997)), ((Nat.shiftLeft 1 1048) ||| (Nat.shiftLeft 1 26677)), (decodePositions 4 0x12b7808adc071f8012c), 0, ((Nat.shiftLeft 1 3647) ||| (Nat.shiftLeft 1 35127)), ((Nat.shiftLeft 1 4994))], [⟨(some 0), 1111, 0, false, 1111⟩, ⟨(some 1), 15712, 11, false, 1312⟩, ⟨(some 2), 4216, 15, false, 1828⟩, ⟨(some 3), 4461, 10, true, 1978⟩, ⟨(some 4), 1528, 0, false, 1528⟩, ⟨(some 5), 21461, 10, false, 5217⟩, ⟨(some 6), 26500, 4, false, 2587⟩, ⟨(some 7), 6346, 0, false, 6346⟩, ⟨(some 8), 1291, 0, false, 1291⟩, ⟨(some 9), 32980, 6, true, 5854⟩], 0x46000022a0140190010040c020080008400a0010b00000000100200001000440⟩,
    0⟩,
  ⟨⟨1314, 0, []⟩,
    ⟨1314, rawLanesWithFallback 1314 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1417) ||| (Nat.shiftLeft 1 33082)), 0, 0, 0, ((Nat.shiftLeft 1 36413)), ((Nat.shiftLeft 1 21226)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33082)), 0, 0, ((Nat.shiftLeft 1 2137) ||| (Nat.shiftLeft 1 25296) ||| (Nat.shiftLeft 1 27293)), 0, 0, ((Nat.shiftLeft 1 1417)), ((Nat.shiftLeft 1 33082)), 0, ((Nat.shiftLeft 1 2137) ||| (Nat.shiftLeft 1 27293)), 0], [⟨(some 2), 4218, 10, false, 1344⟩, ⟨(some 3), 4453, 3, true, 985⟩, ⟨(some 4), 1530, 3, false, 756⟩, ⟨(some 6), 26515, 15, false, 6082⟩], 0x40000800400000000800000040000000000000100100000000014000000000⟩,
    0⟩,
  ⟨⟨1341, 0, []⟩,
    ⟨1341, rawLanesWithFallback 1341 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6253)), 0, ((Nat.shiftLeft 1 6240)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4413, 7, false, 1529⟩, ⟨(some 8), 789, 0, false, 789⟩], 0x800000100000000000000000000000⟩,
    0⟩,
  ⟨⟨1343, 0, []⟩,
    ⟨1343, rawLanesWithFallback 1343 0 #v[0, ((Nat.shiftLeft 1 1139) ||| (Nat.shiftLeft 1 6629)), (decodePositions 5 0x9a200e870110b40de4004c4), 0, ((Nat.shiftLeft 1 16667)), 0, ((Nat.shiftLeft 1 8673) ||| (Nat.shiftLeft 1 13680)), 0, 0, ((Nat.shiftLeft 1 7528) ||| (Nat.shiftLeft 1 31496)), 0, 0, ((Nat.shiftLeft 1 7112)), 0, 0, ((Nat.shiftLeft 1 1139)), 0, ((Nat.shiftLeft 1 17453)), (decodePositions 5 0x7b080e8700d5c00de400384), 0, 0, 0, 0, 0], [⟨(some 0), 964, 0, false, 964⟩, ⟨(some 1), 15743, 11, true, 791⟩, ⟨(some 3), 4415, 10, false, 2231⟩, ⟨(some 4), 2039, 0, false, 2039⟩, ⟨(some 5), 21481, 1, true, 1182⟩, ⟨(some 8), 791, 0, false, 791⟩, ⟨(some 9), 33005, 1, false, 2816⟩], 0x19880200004000000200000000090000001000000200099220000⟩,
    0⟩
]

private theorem apcqiReplayRows9_11_checked : apcqiReplayRows9_11.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_11_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_11 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
