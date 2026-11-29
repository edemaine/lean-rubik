module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_60 : List RawMixedReplayRow := [
  ⟨⟨1895, 0, []⟩, ⟨1895, #v[((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 30720)), ((Nat.shiftLeft 1 6207) ||| (Nat.shiftLeft 1 17988) ||| (Nat.shiftLeft 1 27496)), (decodePositions 4 0x124d61ada0232202f8e), ((Nat.shiftLeft 1 30720)), (decodePositions 4 0xe1b611910069480c52), ((Nat.shiftLeft 1 26039)), ((Nat.shiftLeft 1 6207) ||| (Nat.shiftLeft 1 17988) ||| (Nat.shiftLeft 1 32133)), ((Nat.shiftLeft 1 30720)), ((Nat.shiftLeft 1 25316)), ((Nat.shiftLeft 1 12174) ||| (Nat.shiftLeft 1 34093)), 0, (decodePositions 4 0xee5a1191017c701845), ((Nat.shiftLeft 1 5486) ||| (Nat.shiftLeft 1 32114)), 0, 0, (decodePositions 6 0x49358772d0e1b61ada0232202f8e), ((Nat.shiftLeft 1 23581)), (decodePositions 4 0xf6781191021630339a), ((Nat.shiftLeft 1 12174) ||| (Nat.shiftLeft 1 17988) ||| (Nat.shiftLeft 1 20784)), 0, ((Nat.shiftLeft 1 1276)), ((Nat.shiftLeft 1 17988) ||| (Nat.shiftLeft 1 18607) ||| (Nat.shiftLeft 1 39976)), ((Nat.shiftLeft 1 30720)), ((Nat.shiftLeft 1 17988))], [⟨(some 3), 3967, 10, false, 1194⟩, ⟨(some 6), 27092, 12, false, 6795⟩, ⟨(some 8), 3078, 6, false, 2718⟩, ⟨(some 9), 32131, 2, false, 13966⟩], 0x800803084000002434840012000000010120000084004012420041040024008600⟩, 0⟩,
  ⟨⟨1915, 0, []⟩, ⟨1915, #v[0, 0, ((Nat.shiftLeft 1 31243)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17115)), 0, 0, ((Nat.shiftLeft 1 15436)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6269)), ((Nat.shiftLeft 1 17115)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33685) ||| (Nat.shiftLeft 1 34717) ||| (Nat.shiftLeft 1 38859))], [⟨(some 2), 1088, 15, false, 298⟩, ⟨(some 4), 4773, 10, true, 2129⟩, ⟨(some 5), 21821, 4, false, 5339⟩, ⟨(some 7), 6823, 0, false, 6823⟩], 0x210000000000001001000000000000008000000100000000000000000008000000⟩, 0⟩,
  ⟨⟨1917, 0, []⟩, ⟨1917, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33905)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39854))], [⟨(some 1), 17024, 11, false, 6286⟩, ⟨(some 8), 3069, 10, true, 2103⟩], 0x8000000000000000000000000000000000000000000000010000000000000000⟩, 0⟩,
  ⟨⟨1918, 0, []⟩, ⟨1918, #v[0, 0, ((Nat.shiftLeft 1 3309)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5319) ||| (Nat.shiftLeft 1 6766)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1949, 0, false, 1949⟩, ⟨(some 1), 17022, 14, true, 1306⟩], 0xc00000000000000000000000000000000000800000⟩, 0⟩,
  ⟨⟨1919, 0, []⟩, ⟨1919, #v[((Nat.shiftLeft 1 32252)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32252)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22950)), 0, 0, 0, 0, 0], [⟨(some 2), 1086, 5, true, 162⟩], 0x200000000000004000000000000000000000000000000000008⟩, 0⟩,
  ⟨⟨1927, 0, []⟩, ⟨1927, #v[0, 0, (decodePositions 4 0x951e115f81aad010c4), 0, ((Nat.shiftLeft 1 4061)), ((Nat.shiftLeft 1 4281)), ((Nat.shiftLeft 1 19087)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24133)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4281)), 0, 0, 0], [⟨(some 0), 1816, 0, false, 1816⟩, ⟨(some 1), 17119, 8, false, 5231⟩, ⟨(some 2), 1423, 0, false, 1423⟩], 0x80000000000000400000000000000000000000080400200001800000⟩, 0⟩,
  ⟨⟨1930, 0, []⟩, ⟨1930, #v[0, 0, 0, ((Nat.shiftLeft 1 35887)), 0, (decodePositions 4 0x10bb020ba0372283889), 0, ((Nat.shiftLeft 1 35887) ||| (Nat.shiftLeft 1 40045)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3581)), ((Nat.shiftLeft 1 2744)), ((Nat.shiftLeft 1 22486)), (decodePositions 5 0x388906cea0b2a01024011a4), 0, 0, 0], [⟨(some 0), 1814, 0, false, 1814⟩, ⟨(some 1), 17122, 3, true, 5879⟩, ⟨(some 8), 3474, 0, true, 3402⟩, ⟨(some 9), 32171, 3, true, 6664⟩], 0x206800801000000000000000000000000000c000030100040000000000⟩, 0⟩,
  ⟨⟨1943, 0, []⟩, ⟨1943, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 28344)), 0, ((Nat.shiftLeft 1 18715) ||| (Nat.shiftLeft 1 28344)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17588)), 0, 0, 0, ((Nat.shiftLeft 1 30011)), 0, 0, ((Nat.shiftLeft 1 18097)), 0, 0, 0, 0, 0], [⟨(some 8), 3463, 10, false, 2359⟩, ⟨(some 9), 32180, 11, true, 11564⟩], 0x10000000040000000000800000000000010000040000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_60_checked : mhnbReplayRows12_60.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_60_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_60 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_60_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
