module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_22 : List RawMixedReplayRow := [
  ⟨⟨859, 0, []⟩, ⟨859, #v[((Nat.shiftLeft 1 34013)), ((Nat.shiftLeft 1 34970) ||| (Nat.shiftLeft 1 36840)), (decodePositions 6 0x49e3089940fa12194982deb8565a), 0, ((Nat.shiftLeft 1 1663) ||| (Nat.shiftLeft 1 15867) ||| (Nat.shiftLeft 1 16330)), ((Nat.shiftLeft 1 29203)), ((Nat.shiftLeft 1 15867) ||| (Nat.shiftLeft 1 36840)), 0, 0, (decodePositions 4 0x131f225c902deb80001), ((Nat.shiftLeft 1 1539) ||| (Nat.shiftLeft 1 23148)), ((Nat.shiftLeft 1 32325)), ((Nat.shiftLeft 1 12689) ||| (Nat.shiftLeft 1 15867) ||| (Nat.shiftLeft 1 16330)), 0, ((Nat.shiftLeft 1 2965)), ((Nat.shiftLeft 1 12689) ||| (Nat.shiftLeft 1 39161)), 0, ((Nat.shiftLeft 1 15867) ||| (Nat.shiftLeft 1 18610) ||| (Nat.shiftLeft 1 39161)), ((Nat.shiftLeft 1 39161)), ((Nat.shiftLeft 1 23148)), 0, (decodePositions 8 0x131f22638c4b92093c60fa1219e441fe500073), 0, (decodePositions 5 0x93c60fa121a79c2deb83191)], [⟨(some 2), 3684, 6, false, 1476⟩, ⟨(some 4), 2052, 0, false, 2052⟩, ⟨(some 5), 21047, 9, false, 6335⟩, ⟨(some 7), 5951, 0, false, 5951⟩], 0x250000b400004010090000080400001400100a0340000004208010000012084040⟩, 0⟩,
  ⟨⟨860, 0, []⟩, ⟨860, #v[0, 0, ((Nat.shiftLeft 1 31723)), 0, 0, 0, ((Nat.shiftLeft 1 31723)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3096)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4913, 10, false, 909⟩, ⟨(some 9), 32564, 13, false, 6812⟩], 0x20000000000010000000000100000000⟩, 0⟩,
  ⟨⟨861, 0, []⟩, ⟨861, #v[0, ((Nat.shiftLeft 1 397)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13912)), 0, 0, ((Nat.shiftLeft 1 36700)), ((Nat.shiftLeft 1 21104)), 0, 0, ((Nat.shiftLeft 1 397)), 0, 0, ((Nat.shiftLeft 1 397) ||| (Nat.shiftLeft 1 17329) ||| (Nat.shiftLeft 1 34848)), 0, 0], [⟨(some 0), 841, 8, false, 123⟩, ⟨(some 8), 1184, 0, false, 1184⟩, ⟨(some 9), 32565, 7, true, 6453⟩], 0x1010000000080000080000800000004000000000000000000000000001000⟩, 0⟩,
  ⟨⟨863, 0, []⟩, ⟨863, #v[0, 0, ((Nat.shiftLeft 1 8323)), 0, (decodePositions 4 0x688a0a22c075b80d14), 0, 0, 0, 0, ((Nat.shiftLeft 1 2912)), 0, 0, ((Nat.shiftLeft 1 847)), 0, 0, ((Nat.shiftLeft 1 2912)), 0, 0, ((Nat.shiftLeft 1 34136)), 0, 0, 0, 0, 0], [⟨(some 0), 844, 4, true, 64⟩, ⟨(some 1), 15263, 11, false, 849⟩], 0x80000000400000002000000010000000000000600000800000⟩, 0⟩,
  ⟨⟨867, 0, []⟩, ⟨867, #v[((Nat.shiftLeft 1 9921) ||| (Nat.shiftLeft 1 22175)), ((Nat.shiftLeft 1 34128)), 0, ((Nat.shiftLeft 1 1670)), (decodePositions 4 0x719a08b8010bd812aa), ((Nat.shiftLeft 1 9921)), (decodePositions 4 0xf78a085ec095500fc2), 0, 0, 0, 0, ((Nat.shiftLeft 1 4778) ||| (Nat.shiftLeft 1 14541) ||| (Nat.shiftLeft 1 25006)), ((Nat.shiftLeft 1 8571)), 0, ((Nat.shiftLeft 1 9921) ||| (Nat.shiftLeft 1 28716) ||| (Nat.shiftLeft 1 37863)), ((Nat.shiftLeft 1 15235) ||| (Nat.shiftLeft 1 15539)), 0, ((Nat.shiftLeft 1 13694) ||| (Nat.shiftLeft 1 25006)), ((Nat.shiftLeft 1 1619) ||| (Nat.shiftLeft 1 12731) ||| (Nat.shiftLeft 1 22072)), ((Nat.shiftLeft 1 9921)), ((Nat.shiftLeft 1 9921) ||| (Nat.shiftLeft 1 17416)), ((Nat.shiftLeft 1 15539) ||| (Nat.shiftLeft 1 20198)), (decodePositions 4 0xe61218e302246026c1), ((Nat.shiftLeft 1 15539))], [⟨(some 0), 955, 0, false, 955⟩, ⟨(some 1), 15267, 11, false, 1147⟩, ⟨(some 2), 3640, 7, false, 2248⟩, ⟨(some 4), 2068, 0, false, 2068⟩, ⟨(some 5), 21051, 4, true, 5349⟩, ⟨(some 6), 26043, 8, false, 867⟩, ⟨(some 7), 5889, 0, false, 5889⟩, ⟨(some 8), 1124, 0, false, 1124⟩, ⟨(some 9), 32523, 13, false, 5362⟩], 0x80040a010022018100600088002800100010000000000006008010a40000010208⟩, 0⟩,
  ⟨⟨869, 0, []⟩, ⟨869, #v[((Nat.shiftLeft 1 38944)), ((Nat.shiftLeft 1 12377)), 0, ((Nat.shiftLeft 1 38944)), ((Nat.shiftLeft 1 12377)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1609)), ((Nat.shiftLeft 1 38944)), 0, 0, ((Nat.shiftLeft 1 20431)), ((Nat.shiftLeft 1 20431) ||| (Nat.shiftLeft 1 38944)), 0, ((Nat.shiftLeft 1 38944)), 0, 0, 0, ((Nat.shiftLeft 1 29682)), 0, ((Nat.shiftLeft 1 38944)), 0], [⟨(some 3), 4844, 10, false, 2347⟩, ⟨(some 4), 2066, 0, false, 2066⟩, ⟨(some 6), 26045, 4, true, 1264⟩, ⟨(some 8), 1123, 0, false, 1123⟩, ⟨(some 9), 32525, 13, false, 5374⟩], 0x20000020000000000100000c010000000042000000000000020002000100080⟩, 0⟩,
  ⟨⟨874, 0, []⟩, ⟨874, #v[((Nat.shiftLeft 1 28254) ||| (Nat.shiftLeft 1 36494)), ((Nat.shiftLeft 1 14824)), ((Nat.shiftLeft 1 26134) ||| (Nat.shiftLeft 1 35673)), 0, ((Nat.shiftLeft 1 17845)), ((Nat.shiftLeft 1 12111) ||| (Nat.shiftLeft 1 28254)), ((Nat.shiftLeft 1 6656) ||| (Nat.shiftLeft 1 16371) ||| (Nat.shiftLeft 1 22449)), (decodePositions 4 0xdd181424017a78109b), ((Nat.shiftLeft 1 1951)), ((Nat.shiftLeft 1 38344)), ((Nat.shiftLeft 1 18782) ||| (Nat.shiftLeft 1 20461) ||| (Nat.shiftLeft 1 36652)), ((Nat.shiftLeft 1 6656) ||| (Nat.shiftLeft 1 12732)), ((Nat.shiftLeft 1 5814) ||| (Nat.shiftLeft 1 6656) ||| (Nat.shiftLeft 1 12732)), 0, ((Nat.shiftLeft 1 2752) ||| (Nat.shiftLeft 1 3550) ||| (Nat.shiftLeft 1 12111)), ((Nat.shiftLeft 1 6656) ||| (Nat.shiftLeft 1 10997)), ((Nat.shiftLeft 1 20624) ||| (Nat.shiftLeft 1 28300) ||| (Nat.shiftLeft 1 38507)), ((Nat.shiftLeft 1 3585) ||| (Nat.shiftLeft 1 9904)), ((Nat.shiftLeft 1 9904)), 0, 0, ((Nat.shiftLeft 1 2490)), 0, 0], [⟨(some 0), 950, 0, false, 950⟩, ⟨(some 1), 15274, 11, false, 1142⟩, ⟨(some 2), 3631, 7, false, 2996⟩, ⟨(some 8), 1104, 9, true, 386⟩, ⟨(some 9), 32530, 13, true, 5333⟩], 0x20000010020020280980800602c0001801200c050190120000080a00208⟩, 0⟩,
  ⟨⟨875, 0, []⟩, ⟨875, #v[0, ((Nat.shiftLeft 1 20918)), 0, ((Nat.shiftLeft 1 31675)), 0, 0, ((Nat.shiftLeft 1 19934)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4833, 10, false, 3047⟩, ⟨(some 4), 2072, 0, false, 2072⟩], 0x400000002000010000⟩, 0⟩
]

private theorem mhnbReplayRows12_22_checked : mhnbReplayRows12_22.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_22_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_22 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_22_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
