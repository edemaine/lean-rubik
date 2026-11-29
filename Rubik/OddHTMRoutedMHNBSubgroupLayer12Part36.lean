module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_36 : List RawMixedReplayRow := [
  ⟨⟨1136, 0, []⟩, ⟨1136, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4323)), 0, 0, ((Nat.shiftLeft 1 38901)), ((Nat.shiftLeft 1 4323)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4323)), 0, ((Nat.shiftLeft 1 5599)), 0], [⟨(some 2), 4043, 10, false, 1139⟩, ⟨(some 4), 1819, 0, true, 1813⟩, ⟨(some 5), 20906, 9, false, 764⟩], 0x20000200000000000000008020000000100000000000000000000000000000⟩, 0⟩,
  ⟨⟨1137, 0, []⟩, ⟨1137, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13650))], [⟨(some 0), 1284, 0, false, 1284⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1138, 0, []⟩, ⟨1138, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5047)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26308, 14, false, 1891⟩], 0x200000000000000000000000000000⟩, 0⟩,
  ⟨⟨1139, 0, []⟩, ⟨1139, #v[0, ((Nat.shiftLeft 1 38476)), 0, ((Nat.shiftLeft 1 15471)), 0, 0, ((Nat.shiftLeft 1 1190)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19746)), 0, 0, 0, ((Nat.shiftLeft 1 9540)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8767) ||| (Nat.shiftLeft 1 10455) ||| (Nat.shiftLeft 1 15343)), 0, 0], [⟨(some 0), 1287, 0, false, 1287⟩, ⟨(some 1), 15539, 11, false, 879⟩, ⟨(some 9), 32789, 7, true, 6208⟩], 0x2020000000000000000800000000008000000000000080000000800001000⟩, 0⟩,
  ⟨⟨1141, 0, []⟩, ⟨1141, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1968)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 20919, 5, false, 6668⟩], 0x4000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1142, 0, []⟩, ⟨1142, #v[0, ((Nat.shiftLeft 1 33242)), ((Nat.shiftLeft 1 14386)), ((Nat.shiftLeft 1 3548) ||| (Nat.shiftLeft 1 14137)), ((Nat.shiftLeft 1 14386) ||| (Nat.shiftLeft 1 22303) ||| (Nat.shiftLeft 1 23401)), ((Nat.shiftLeft 1 10318) ||| (Nat.shiftLeft 1 13679) ||| (Nat.shiftLeft 1 14137)), ((Nat.shiftLeft 1 14386)), ((Nat.shiftLeft 1 16849) ||| (Nat.shiftLeft 1 36906)), 0, ((Nat.shiftLeft 1 14386)), 0, ((Nat.shiftLeft 1 11038)), 0, 0, 0, ((Nat.shiftLeft 1 36928)), 0, ((Nat.shiftLeft 1 14386)), ((Nat.shiftLeft 1 8372)), 0, ((Nat.shiftLeft 1 29847)), 0, ((Nat.shiftLeft 1 29847)), ((Nat.shiftLeft 1 8372) ||| (Nat.shiftLeft 1 11038))], [⟨(some 0), 1282, 0, false, 1282⟩, ⟨(some 1), 15542, 11, false, 874⟩, ⟨(some 7), 6062, 6, false, 1389⟩, ⟨(some 8), 950, 0, false, 950⟩, ⟨(some 9), 32796, 6, false, 1885⟩], 0x408008000020004000100000800000000400000010004080090060240000801000⟩, 0⟩,
  ⟨⟨1143, 0, []⟩, ⟨1143, #v[0, 0, ((Nat.shiftLeft 1 2019) ||| (Nat.shiftLeft 1 18938)), 0, ((Nat.shiftLeft 1 2019) ||| (Nat.shiftLeft 1 38996)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2019) ||| (Nat.shiftLeft 1 11993) ||| (Nat.shiftLeft 1 34274)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4827) ||| (Nat.shiftLeft 1 36647)), 0, ((Nat.shiftLeft 1 29635))], [⟨(some 0), 1283, 0, false, 1283⟩, ⟨(some 3), 4799, 0, true, 1953⟩, ⟨(some 6), 26317, 9, true, 7107⟩], 0x100000010000000000000000000000000100000000000000000001200004000000⟩, 0⟩,
  ⟨⟨1144, 0, []⟩, ⟨1144, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19205)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32801, 4, false, 5919⟩], 0x200000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_36_checked : mhnbReplayRows12_36.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_36_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_36 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_36_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
