module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_21 : List RawMixedReplayRow := [
  ⟨⟨29424, 0, []⟩, ⟨29424, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29871)), 0, ((Nat.shiftLeft 1 4996)), 0, ((Nat.shiftLeft 1 9969) ||| (Nat.shiftLeft 1 19548)), 0, 0, 0, ((Nat.shiftLeft 1 27168) ||| (Nat.shiftLeft 1 37554)), 0, ((Nat.shiftLeft 1 35430)), ((Nat.shiftLeft 1 25682)), 0, ((Nat.shiftLeft 1 4996) ||| (Nat.shiftLeft 1 9969)), 0, 0, ((Nat.shiftLeft 1 4996)), 0], [⟨(some 1), 29431, 4, false, 7412⟩, ⟨(some 2), 29665, 9, false, 9294⟩, ⟨(some 3), 26676, 6, true, 2076⟩, ⟨(some 5), 9294, 0, false, 9294⟩, ⟨(some 6), 4284, 0, true, 2076⟩], 0x40000001800000200800030000000000100000800000400000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_21_checked : mhnbReplayRows10_21.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_21_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_21 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_21_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
