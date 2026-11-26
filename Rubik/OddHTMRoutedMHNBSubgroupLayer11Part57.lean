module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_57 : List RawMixedReplayRow := [
  ⟨⟨6785, 0, []⟩, ⟨6785, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 23130) ||| (Nat.shiftLeft 1 28262)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18117)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11105, 11, false, 6785⟩], 0x800000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨6795, 0, []⟩, ⟨6795, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27770)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1030)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 7147, 0, false, 7147⟩, ⟨(some 9), 6483, 8, false, 850⟩], 0x80000000000000000010000000000000000000000000⟩, 0⟩,
  ⟨⟨6799, 0, []⟩, ⟨6799, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27691)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8891, 15, true, 2025⟩], 0x800000000000000⟩, 0⟩,
  ⟨⟨6802, 0, []⟩, ⟨6802, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34792)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17033)), 0, 0, 0, 0, 0], [⟨(some 0), 7142, 0, false, 7142⟩], 0x80000000000000000000000000020000000000000000000000⟩, 0⟩,
  ⟨⟨6812, 0, []⟩, ⟨6812, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13611) ||| (Nat.shiftLeft 1 23248)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13611)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 6119, 0, false, 6119⟩, ⟨(some 6), 21811, 3, false, 1385⟩, ⟨(some 7), 27093, 12, false, 7173⟩], 0x2000000000000001800000000000000000000000⟩, 0⟩,
  ⟨⟨6814, 0, []⟩, ⟨6814, #v[0, 0, ((Nat.shiftLeft 1 29765)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38479, 6, false, 7628⟩], 0x80000000⟩, 0⟩,
  ⟨⟨6823, 0, []⟩, ⟨6823, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29445)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38455, 12, true, 6884⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6869, 0, []⟩, ⟨6869, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21795)), 0, ((Nat.shiftLeft 1 20251)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21795)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11189, 11, false, 6877⟩, ⟨(some 5), 1613, 4, false, 185⟩], 0x400000000000000000000000800000200000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_57_checked : mhnbReplayRows11_57.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_57_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_57 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_57_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
