module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_36 : List RawMixedReplayRow := [
  ⟨⟨2635, 0, []⟩, ⟨2635, #v[((Nat.shiftLeft 1 3514)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17759, 10, true, 7427⟩], 0x4⟩, 0⟩,
  ⟨⟨2647, 0, []⟩, ⟨2647, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35600)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28092)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 4696, 15, true, 868⟩, ⟨(some 8), 2699, 0, false, 2699⟩], 0x100000000000000000001000000000000000000000000000⟩, 0⟩,
  ⟨⟨2663, 0, []⟩, ⟨2663, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28576)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14847)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34098)), 0, 0, ((Nat.shiftLeft 1 26322)), 0, 0, 0], [⟨(some 2), 2879, 10, true, 2747⟩, ⟨(some 4), 2270, 10, false, 1495⟩, ⟨(some 8), 2693, 10, false, 2357⟩], 0x80000001000000000000000000020000000000010000000000000000⟩, 0⟩,
  ⟨⟨2699, 0, []⟩, ⟨2699, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29861)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17818, 14, false, 5229⟩], 0x80000000000000000000⟩, 0⟩,
  ⟨⟨2718, 0, []⟩, ⟨2718, #v[((Nat.shiftLeft 1 3367) ||| (Nat.shiftLeft 1 33288)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13442)), 0, 0, 0, 0], [⟨(some 0), 4745, 10, false, 1895⟩, ⟨(some 1), 17792, 6, false, 1895⟩, ⟨(some 3), 2382, 0, false, 2382⟩], 0x80000000000000000000000000000000000000000000000000012⟩, 0⟩,
  ⟨⟨2719, 0, []⟩, ⟨2719, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39923)), ((Nat.shiftLeft 1 39923)), 0, 0, 0], [⟨(some 5), 23599, 10, false, 7423⟩], 0x400800000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2723, 0, []⟩, ⟨2723, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 16807)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3226)), ((Nat.shiftLeft 1 18175)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2840, 0, false, 2840⟩, ⟨(some 7), 5597, 8, true, 1279⟩], 0x20800000000000010000000000000⟩, 0⟩,
  ⟨⟨2729, 0, []⟩, ⟨2729, #v[0, 0, 0, ((Nat.shiftLeft 1 34368)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17789, 10, true, 7912⟩], 0x800000000⟩, 0⟩
]

private theorem mhnbReplayRows11_36_checked : mhnbReplayRows11_36.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_36_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_36 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_36_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
