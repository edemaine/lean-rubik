module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_56 : List RawMixedReplayRow := [
  ⟨⟨6641, 0, []⟩, ⟨6641, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38845)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6702, 14, false, 2038⟩], 0x4000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6645, 0, []⟩, ⟨6645, #v[0, ((Nat.shiftLeft 1 5574)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12044)), 0, ((Nat.shiftLeft 1 20718)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29035)), 0, 0, 0, 0, 0], [⟨(some 0), 6697, 3, false, 231⟩, ⟨(some 1), 10965, 11, false, 6909⟩, ⟨(some 8), 38793, 14, false, 7115⟩], 0x80000000000000000008000010000000000000000000100000⟩, 0⟩,
  ⟨⟨6659, 0, []⟩, ⟨6659, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23705)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10979, 5, true, 6663⟩], 0x200000000000000⟩, 0⟩,
  ⟨⟨6665, 0, []⟩, ⟨6665, #v[0, 0, ((Nat.shiftLeft 1 9307) ||| (Nat.shiftLeft 1 24946)), 0, ((Nat.shiftLeft 1 24946)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20493) ||| (Nat.shiftLeft 1 26256) ||| (Nat.shiftLeft 1 40069)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24946)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 10985, 11, false, 6761⟩, ⟨(some 8), 38773, 1, false, 1966⟩, ⟨(some 9), 7019, 0, false, 7019⟩], 0x200000000000000000003020000000000000400001000000⟩, 0⟩,
  ⟨⟨6683, 0, []⟩, ⟨6683, #v[0, 0, 0, ((Nat.shiftLeft 1 32685)), 0, ((Nat.shiftLeft 1 33281)), 0, 0, ((Nat.shiftLeft 1 3440)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32685)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5867, 0, false, 5867⟩, ⟨(some 4), 10064, 8, false, 5867⟩, ⟨(some 5), 1769, 10, true, 1413⟩], 0x2000000000000000000000080000002000008000000000⟩, 0⟩,
  ⟨⟨6760, 0, []⟩, ⟨6760, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24919)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8998, 15, false, 6884⟩], 0x200000000000000000000⟩, 0⟩,
  ⟨⟨6761, 0, []⟩, ⟨6761, #v[0, 0, ((Nat.shiftLeft 1 27710)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8418)), 0, 0, ((Nat.shiftLeft 1 27710)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3909) ||| (Nat.shiftLeft 1 7864)), 0, 0], [⟨(some 6), 21736, 1, false, 5872⟩, ⟨(some 9), 6509, 13, true, 2002⟩], 0x400000000000000000000000400000000400000000000000000100000000⟩, 0⟩,
  ⟨⟨6783, 0, []⟩, ⟨6783, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18828)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6535, 13, true, 1999⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_56_checked : mhnbReplayRows11_56.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_56_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_56 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_56_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
