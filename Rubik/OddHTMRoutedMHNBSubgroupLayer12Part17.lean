module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_17 : List RawMixedReplayRow := [
  ⟨⟨745, 0, []⟩, ⟨745, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28243)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32693))], [⟨(some 8), 1351, 0, false, 1351⟩, ⟨(some 9), 32665, 3, true, 2347⟩], 0x400000000000000000000080000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨746, 0, []⟩, ⟨746, #v[0, 0, ((Nat.shiftLeft 1 10024)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32666, 9, false, 1352⟩], 0x100000000⟩, 0⟩,
  ⟨⟨748, 0, []⟩, ⟨748, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23116))], [⟨(some 1), 15148, 7, true, 148⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨751, 0, []⟩, ⟨751, #v[((Nat.shiftLeft 1 32756)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32756)), 0, ((Nat.shiftLeft 1 8570)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32756)), ((Nat.shiftLeft 1 4296))], [⟨(some 4), 1594, 0, true, 1438⟩, ⟨(some 5), 21169, 9, false, 5357⟩, ⟨(some 8), 1345, 0, false, 1345⟩], 0x400100000000000000000000000000200000080000000000000000000000000020⟩, 0⟩,
  ⟨⟨752, 0, []⟩, ⟨752, #v[0, 0, ((Nat.shiftLeft 1 20669)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15411)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32165)), 0, 0, ((Nat.shiftLeft 1 32165)), 0, 0], [⟨(some 3), 4950, 0, true, 1374⟩, ⟨(some 4), 1591, 0, true, 1135⟩], 0x80000000400000000000000000040000000000000000000000008000000⟩, 0⟩,
  ⟨⟨753, 0, []⟩, ⟨753, #v[((Nat.shiftLeft 1 32025)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32025)), 0, ((Nat.shiftLeft 1 32025)), ((Nat.shiftLeft 1 1528) ||| (Nat.shiftLeft 1 31715)), ((Nat.shiftLeft 1 31508)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2138)), 0, ((Nat.shiftLeft 1 32025)), 0, ((Nat.shiftLeft 1 32025)), ((Nat.shiftLeft 1 1197) ||| (Nat.shiftLeft 1 17091))], [⟨(some 0), 828, 0, false, 828⟩, ⟨(some 1), 15153, 11, false, 1103⟩, ⟨(some 8), 1347, 0, false, 1347⟩, ⟨(some 9), 32673, 1, false, 6431⟩], 0xc00800002000000080000000000000004008800002000000000000000000000200⟩, 0⟩,
  ⟨⟨754, 0, []⟩, ⟨754, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24217)), 0, 0, 0, 0, 0, 0], [⟨(some 5), 21172, 5, true, 1987⟩], 0x2000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨755, 0, []⟩, ⟨755, #v[((Nat.shiftLeft 1 3187) ||| (Nat.shiftLeft 1 15098)), ((Nat.shiftLeft 1 13128)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39495)), ((Nat.shiftLeft 1 25817)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8209) ||| (Nat.shiftLeft 1 14168)), ((Nat.shiftLeft 1 21981)), ((Nat.shiftLeft 1 11493)), 0, 0, 0, ((Nat.shiftLeft 1 11493) ||| (Nat.shiftLeft 1 25587)), ((Nat.shiftLeft 1 39495)), ((Nat.shiftLeft 1 25587)), 0], [⟨(some 0), 831, 0, true, 803⟩, ⟨(some 1), 15155, 13, true, 971⟩], 0x10010060000000000200800800000000000000000040080000000000002006⟩, 0⟩
]

private theorem mhnbReplayRows12_17_checked : mhnbReplayRows12_17.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_17_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_17 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
