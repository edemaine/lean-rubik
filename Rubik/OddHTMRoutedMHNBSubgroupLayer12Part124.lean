module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_124 : List RawMixedReplayRow := [
  ⟨⟨7642, 0, []⟩, ⟨7642, #v[0, ((Nat.shiftLeft 1 21374)), 0, ((Nat.shiftLeft 1 21377)), 0, ((Nat.shiftLeft 1 21377)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19825) ||| (Nat.shiftLeft 1 34529)), ((Nat.shiftLeft 1 21377)), ((Nat.shiftLeft 1 4917) ||| (Nat.shiftLeft 1 21377) ||| (Nat.shiftLeft 1 29211)), 0, ((Nat.shiftLeft 1 21377)), ((Nat.shiftLeft 1 21374)), 0, ((Nat.shiftLeft 1 21377)), 0, 0, 0, 0], [⟨(some 1), 12677, 15, true, 7118⟩, ⟨(some 2), 7673, 6, true, 6231⟩, ⟨(some 3), 7578, 5, true, 1345⟩, ⟨(some 6), 20476, 2, false, 2048⟩, ⟨(some 8), 37646, 12, false, 7651⟩, ⟨(some 9), 6173, 8, false, 2145⟩], 0x200010000800102004404000000000000000004000001000100000⟩, 0⟩,
  ⟨⟨7645, 0, []⟩, ⟨7645, #v[((Nat.shiftLeft 1 4623)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4623)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3447)), 0], [⟨(some 3), 7577, 15, true, 1955⟩], 0x40000000000000000000000000000000000000000000000800000000000010⟩, 0⟩,
  ⟨⟨7650, 0, []⟩, ⟨7650, #v[0, ((Nat.shiftLeft 1 29644)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6191, 5, true, 5927⟩], 0x200000⟩, 0⟩,
  ⟨⟨7651, 0, []⟩, ⟨7651, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 33610)), 0, ((Nat.shiftLeft 1 33610)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33610)), 0, 0, ((Nat.shiftLeft 1 33610)), 0, 0], [⟨(some 8), 37635, 13, false, 7642⟩], 0x1000000008000000000000000000000000000000008000020000000000000⟩, 0⟩,
  ⟨⟨7654, 0, []⟩, ⟨7654, #v[0, 0, ((Nat.shiftLeft 1 19702)), 0, ((Nat.shiftLeft 1 19702)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34418)), 0, 0, ((Nat.shiftLeft 1 19702)), ((Nat.shiftLeft 1 20269)), 0, 0, 0, 0], [⟨(some 2), 7679, 0, false, 7679⟩, ⟨(some 5), 3334, 0, true, 1402⟩, ⟨(some 8), 37637, 13, false, 7654⟩], 0x108000000008000000000000000000000000000020000080000000⟩, 0⟩,
  ⟨⟨7655, 0, []⟩, ⟨7655, #v[0, ((Nat.shiftLeft 1 38764)), ((Nat.shiftLeft 1 17897)), 0, ((Nat.shiftLeft 1 38764)), 0, ((Nat.shiftLeft 1 12303) ||| (Nat.shiftLeft 1 27235)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38764)), 0, 0, 0, ((Nat.shiftLeft 1 2075) ||| (Nat.shiftLeft 1 2441)), 0, ((Nat.shiftLeft 1 38764)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 9892, 4, true, 2303⟩, ⟨(some 1), 12693, 0, false, 12693⟩, ⟨(some 8), 37636, 13, false, 7636⟩], 0x10000040400000000400000000000008100020000001100000⟩, 0⟩,
  ⟨⟨7657, 0, []⟩, ⟨7657, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11475)), 0, 0], [⟨(some 1), 12719, 12, false, 7769⟩], 0x20000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7669, 0, []⟩, ⟨7669, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8671)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24700))], [⟨(some 9), 6223, 0, false, 6223⟩], 0x800000000000000000000000000000000000000000000010000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_124_checked : mhnbReplayRows12_124.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_124_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_124 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_124_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
