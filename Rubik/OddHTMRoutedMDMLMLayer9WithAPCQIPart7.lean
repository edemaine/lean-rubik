module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_7 : List RawMixedReplayRow := [
  ⟨⟨959, 0, []⟩,
    ⟨959, rawLanesWithFallback 959 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9101)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26141, 4, true, 1263⟩], 0x800000000000000000000000⟩,
    0⟩,
  ⟨⟨964, 0, []⟩,
    ⟨964, rawLanesWithFallback 964 0 #v[0, (decodePositions 4 0x11dfc13188127e00cda), ((Nat.shiftLeft 1 14808) ||| (Nat.shiftLeft 1 26172)), ((Nat.shiftLeft 1 944)), ((Nat.shiftLeft 1 14808) ||| (Nat.shiftLeft 1 26051)), 0, (decodePositions 4 0x98c409bb8127e00cda), ((Nat.shiftLeft 1 6684) ||| (Nat.shiftLeft 1 18848) ||| (Nat.shiftLeft 1 31760)), 0, 0, ((Nat.shiftLeft 1 6684)), 0, 0, ((Nat.shiftLeft 1 1651) ||| (Nat.shiftLeft 1 7530) ||| (Nat.shiftLeft 1 16476)), 0, 0, ((Nat.shiftLeft 1 32412)), 0, ((Nat.shiftLeft 1 1407) ||| (Nat.shiftLeft 1 9468)), ((Nat.shiftLeft 1 6376) ||| (Nat.shiftLeft 1 33943)), 0, 0, ((Nat.shiftLeft 1 4370)), ((Nat.shiftLeft 1 14808) ||| (Nat.shiftLeft 1 31452))], [⟨(some 0), 1343, 0, false, 1343⟩, ⟨(some 1), 15364, 11, false, 780⟩, ⟨(some 2), 3879, 10, true, 1241⟩, ⟨(some 4), 1797, 10, true, 899⟩, ⟨(some 5), 21244, 15, false, 985⟩, ⟨(some 7), 5770, 5, false, 853⟩, ⟨(some 8), 1030, 14, false, 969⟩, ⟨(some 9), 32404, 13, false, 316⟩], 0x8088000000020002000008000001010000010000000080c50000006004018b0000⟩,
    0⟩,
  ⟨⟨969, 0, []⟩,
    ⟨969, rawLanesWithFallback 969 0 #v[0, ((Nat.shiftLeft 1 9450) ||| (Nat.shiftLeft 1 28731)), ((Nat.shiftLeft 1 996) ||| (Nat.shiftLeft 1 16218) ||| (Nat.shiftLeft 1 28731)), 0, ((Nat.shiftLeft 1 16218) ||| (Nat.shiftLeft 1 21308)), 0, ((Nat.shiftLeft 1 18524) ||| (Nat.shiftLeft 1 20433)), ((Nat.shiftLeft 1 16298)), 0, 0, ((Nat.shiftLeft 1 1184)), ((Nat.shiftLeft 1 21131)), ((Nat.shiftLeft 1 7441) ||| (Nat.shiftLeft 1 30921) ||| (Nat.shiftLeft 1 32971)), 0, 0, ((Nat.shiftLeft 1 16218)), 0, ((Nat.shiftLeft 1 21131) ||| (Nat.shiftLeft 1 33341)), (decodePositions 4 0xe07614cf024f403bcf), 0, 0, ((Nat.shiftLeft 1 28731) ||| (Nat.shiftLeft 1 39683)), 0, (decodePositions 6 0x43790703b0a67813f441fad00981)], [⟨(some 0), 1332, 15, false, 964⟩, ⟨(some 1), 15369, 11, false, 791⟩, ⟨(some 2), 3875, 10, true, 1245⟩, ⟨(some 3), 4640, 10, true, 932⟩, ⟨(some 7), 5763, 8, false, 848⟩, ⟨(some 8), 1016, 0, false, 1016⟩, ⟨(some 9), 32409, 13, false, 321⟩], 0x41c0000500000081b000002000000040c400800000004018000001200084a01000⟩,
    0⟩,
  ⟨⟨983, 0, []⟩,
    ⟨983, rawLanesWithFallback 983 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13129)), 0, 0, ((Nat.shiftLeft 1 13129)), 0, 0, ((Nat.shiftLeft 1 1321)), ((Nat.shiftLeft 1 13129)), 0, ((Nat.shiftLeft 1 13129)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4637, 10, false, 791⟩, ⟨(some 6), 25943, 1, true, 791⟩, ⟨(some 8), 1013, 0, false, 1013⟩], 0x8000004100000000040000001000000000000000000000⟩,
    0⟩,
  ⟨⟨985, 0, []⟩,
    ⟨985, rawLanesWithFallback 985 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10778)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21509)), 0, 0, ((Nat.shiftLeft 1 21509)), 0, 0, 0, ((Nat.shiftLeft 1 26531)), 0, 0, 0], [⟨(some 2), 3912, 10, true, 756⟩, ⟨(some 3), 4668, 12, false, 853⟩, ⟨(some 4), 1698, 14, false, 964⟩], 0x200000000001000000004000000000000000100000000000000000000⟩,
    0⟩,
  ⟨⟨995, 0, []⟩,
    ⟨995, rawLanesWithFallback 995 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23013)), ((Nat.shiftLeft 1 39225)), 0, ((Nat.shiftLeft 1 19578)), ((Nat.shiftLeft 1 24807)), 0, 0, ((Nat.shiftLeft 1 23013)), 0, 0, 0, 0, 0], [⟨(some 2), 3920, 10, true, 878⟩, ⟨(some 4), 1689, 10, true, 1384⟩, ⟨(some 7), 5813, 4, true, 1987⟩], 0x800000001040000100010000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨999, 0, []⟩,
    ⟨999, rawLanesWithFallback 999 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1113) ||| (Nat.shiftLeft 1 11404)), 0, 0, ((Nat.shiftLeft 1 884) ||| (Nat.shiftLeft 1 27220)), 0, 0, 0, ((Nat.shiftLeft 1 1113) ||| (Nat.shiftLeft 1 38132)), ((Nat.shiftLeft 1 1326)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1113) ||| (Nat.shiftLeft 1 38132)), 0, ((Nat.shiftLeft 1 2864)), ((Nat.shiftLeft 1 22997)), 0], [⟨(some 0), 1427, 0, false, 1427⟩, ⟨(some 2), 3934, 10, true, 1120⟩, ⟨(some 4), 1684, 10, false, 736⟩, ⟨(some 5), 21279, 10, false, 6945⟩, ⟨(some 7), 5821, 0, false, 5821⟩, ⟨(some 8), 1068, 10, true, 985⟩], 0x400040000800000000000000000000200080000000008080000005000000000⟩,
    0⟩,
  ⟨⟨1004, 0, []⟩,
    ⟨1004, rawLanesWithFallback 1004 0 #v[0, ((Nat.shiftLeft 1 31033)), 0, 0, 0, ((Nat.shiftLeft 1 2167)), 0, ((Nat.shiftLeft 1 1611)), ((Nat.shiftLeft 1 1611) ||| (Nat.shiftLeft 1 2167)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3929, 10, true, 1359⟩, ⟨(some 5), 21284, 6, false, 9655⟩], 0x480800000400000000004000⟩,
    0⟩,
  ⟨⟨1010, 0, []⟩,
    ⟨1010, rawLanesWithFallback 1010 0 #v[((Nat.shiftLeft 1 843)), 0, 0, ((Nat.shiftLeft 1 843)), 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0], [⟨(some 2), 3904, 10, true, 867⟩, ⟨(some 7), 5792, 9, true, 867⟩], 0x2000000000000000000000000020000000000000400001000000008⟩,
    0⟩,
  ⟨⟨1013, 0, []⟩,
    ⟨1013, rawLanesWithFallback 1013 0 #v[0, ((Nat.shiftLeft 1 957)), ((Nat.shiftLeft 1 1417)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 957) ||| (Nat.shiftLeft 1 21021)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1414, 0, false, 1414⟩, ⟨(some 9), 32453, 7, true, 1162⟩], 0x804000000000000000000000100001000⟩,
    0⟩,
  ⟨⟨1016, 0, []⟩,
    ⟨1016, rawLanesWithFallback 1016 0 #v[((Nat.shiftLeft 1 7521) ||| (Nat.shiftLeft 1 9383) ||| (Nat.shiftLeft 1 27180)), ((Nat.shiftLeft 1 2252) ||| (Nat.shiftLeft 1 3820) ||| (Nat.shiftLeft 1 21163)), 0, ((Nat.shiftLeft 1 3241) ||| (Nat.shiftLeft 1 29186) ||| (Nat.shiftLeft 1 35739)), ((Nat.shiftLeft 1 2252) ||| (Nat.shiftLeft 1 2319)), 0, 0, ((Nat.shiftLeft 1 7521) ||| (Nat.shiftLeft 1 19498)), ((Nat.shiftLeft 1 21260)), 0, ((Nat.shiftLeft 1 16108)), 0, 0, ((Nat.shiftLeft 1 9383)), 0, 0, ((Nat.shiftLeft 1 3805) ||| (Nat.shiftLeft 1 7163)), ((Nat.shiftLeft 1 3820)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30648)), 0], [⟨(some 0), 1405, 0, false, 1405⟩, ⟨(some 1), 15416, 6, false, 969⟩, ⟨(some 2), 3892, 10, true, 747⟩, ⟨(some 4), 1751, 10, true, 1197⟩, ⟨(some 7), 5786, 9, true, 747⟩, ⟨(some 8), 969, 0, false, 969⟩, ⟨(some 9), 32456, 6, false, 1405⟩], 0x1000000000000042200000010000000100000200c000000000844400190204⟩,
    0⟩,
  ⟨⟨1033, 0, []⟩,
    ⟨1033, rawLanesWithFallback 1033 0 #v[0, 0, 0, ((Nat.shiftLeft 1 173)), 0, ((Nat.shiftLeft 1 5072)), 0, ((Nat.shiftLeft 1 5072)), ((Nat.shiftLeft 1 20829)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3949, 10, true, 1363⟩, ⟨(some 3), 4579, 10, true, 954⟩, ⟨(some 7), 5839, 3, true, 5242⟩], 0x80100000800020000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_7_checked : apcqiReplayRows9_7.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_7_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_7 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
