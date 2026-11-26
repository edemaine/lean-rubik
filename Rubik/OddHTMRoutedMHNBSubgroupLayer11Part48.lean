module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_48 : List RawMixedReplayRow := [
  ⟨⟨5925, 0, []⟩, ⟨5925, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21196)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7120, 0, false, 7120⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨5927, 0, []⟩, ⟨5927, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22644)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9881, 14, true, 6215⟩], 0x4000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5951, 0, []⟩, ⟨5951, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16324)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8627)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17799)), 0, 0, 0, 0], [⟨(some 8), 36367, 1, true, 1375⟩, ⟨(some 9), 7386, 5, true, 1375⟩], 0x4000000000000100000000000001000000000000000000000000000⟩, 0⟩,
  ⟨⟨5967, 0, []⟩, ⟨5967, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30650)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37116)), 0], [⟨(some 0), 5939, 0, false, 5939⟩, ⟨(some 1), 10167, 11, true, 1815⟩], 0x8000000000000000000000000000000000020000000000000000000000000⟩, 0⟩,
  ⟨⟨5968, 0, []⟩, ⟨5968, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29143)), 0, 0, 0, ((Nat.shiftLeft 1 15635)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16432)), 0, 0, 0], [⟨(some 5), 917, 10, true, 333⟩, ⟨(some 8), 36451, 10, true, 6799⟩], 0x2000000000000000010000000000100000000000000000000000000000⟩, 0⟩,
  ⟨⟨5997, 0, []⟩, ⟨5997, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15560)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31252)), 0, ((Nat.shiftLeft 1 31252)), 0], [⟨(some 1), 10197, 11, true, 1817⟩, ⟨(some 4), 7168, 10, true, 6928⟩], 0x80000200000000000000000000000000000000000000000200000000000000⟩, 0⟩,
  ⟨⟨6035, 0, []⟩, ⟨6035, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21185)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7282, 13, false, 2355⟩], 0x20000000000000000⟩, 0⟩,
  ⟨⟨6044, 0, []⟩, ⟨6044, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10468)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 20949, 6, false, 6067⟩], 0x1000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_48_checked : mhnbReplayRows11_48.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_48_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_48 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_48_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
